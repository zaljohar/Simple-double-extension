#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_ABORT_ON_PANIC=1
export LC_ALL=C.UTF-8

out="$PWD/five-lock-evidence"
mkdir -p "$out"
rm -f "$out"/{PASS.txt,semantic-verdict.tsv,verdict.tsv,tool-binaries.sha256,isolation.txt,comparator-builtin-setup.log,comparator-parent-netns.txt}
exec > >(tee "$out/run.log") 2>&1
trap 'rc=$?; if ((rc != 0)); then echo "Verification stopped (exit $rc)"; fi' EXIT

printf 'stage\tresult\n' > "$out/verdict.tsv"
record() { printf '%s\tPASS\n' "$1" | tee -a "$out/verdict.tsv"; }

sha256sum -c specification.sha256
lean --version | tee "$out/toolchain.txt"
grep -F 'version 4.36.0' "$out/toolchain.txt"
lake --version | tee -a "$out/toolchain.txt"
prefix="$(lean --print-prefix)"
for program in leanexport leanchecker leanchecker-paranoid con-leche con-ron nanoda_bin lean4lean; do
  test -x "$prefix/bin/$program"
  sha256sum "$prefix/bin/$program" >> "$out/tool-binaries.sha256"
done
command -v bwrap >/dev/null
cp lean-toolchain lakefile.toml lake-manifest.json comparator.json specification.sha256 "$out/"
sha256sum DEST.lean DEST/*.lean Challenge.lean Solution.lean VerificationAudit.lean \
  scripts/*.sh scripts/*.py .github/workflows/verify.yml > "$out/source.sha256"

bash scripts/verify.sh 2>&1 | tee "$out/native-build.log"
cp axiom-audit.log "$out/native-axiom-audit.log"
record 'Lean build and trust-0 endpoint elaboration'

lake env lean --trust=0 VerificationAudit.lean 2>&1 | tee "$out/axiom-audit.log"
python3 scripts/semantic_audit.py "$out/axiom-audit.log" "$out/semantic-verdict.tsv"
cat "$out/semantic-verdict.tsv"
record 'Semantic audits S1-S7'

lake build Challenge Solution 2>&1 | tee "$out/challenge-build.log"
python3 - <<'PY' > "$out/theorem-targets.txt"
import json
from pathlib import Path
print(*json.loads(Path("comparator.json").read_text())["theorem_names"], sep="\n")
PY
mapfile -t targets < "$out/theorem-targets.txt"
roots=(Quot Quot.mk Quot.lift Quot.ind "${targets[@]}"
  propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd
  Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft
  Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String
  String.mk Char optParam autoParam semiOutParam outParam)
for module in Challenge Solution; do
  lake env leanexport "$module" -- "${roots[@]}" > "$out/$module.ndjson" 2> "$out/$module-export.log"
  test -s "$out/$module.ndjson"
done
(cd "$out" && sha256sum Challenge.ndjson Solution.ndjson > SHA256SUMS)

proof="$out/Solution.ndjson"
comparator=(lake comparator --config=comparator.json
  --challenge-from-export="$out/Challenge.ndjson" \
  --solution-from-export="$proof" --paranoid)
if "${comparator[@]}" 2>&1 | tee "$out/comparator.log"; then
  printf 'Comparator sandbox enabled with its own network namespace\n' > "$out/isolation.txt"
elif grep -Fq 'bwrap: loopback: Failed to create NETLINK_ROUTE socket' "$out/comparator.log"; then
  mv "$out/comparator.log" "$out/comparator-builtin-setup.log"
  echo 'Retrying Comparator inside a separately created private network namespace'
  readlink /proc/self/ns/net > "$out/comparator-parent-netns.txt"
  unshare --user --map-current-user --net -- env \
    COMPARATOR_BWRAP="$PWD/scripts/comparator-bwrap.sh" \
    "${comparator[@]}" 2>&1 | tee "$out/comparator.log"
  printf 'Comparator Bubblewrap sandbox enabled inside a separately created private network namespace\n' > "$out/isolation.txt"
else
  exit 1
fi
for kernel in 'Lean default' 'Lean paranoid' con-leche con-ron nanoda lean4lean; do
  grep -Fx "$kernel kernel accepts the solution" "$out/comparator.log"
done
grep -Fx 'Your solution is okay!' "$out/comparator.log"
record 'Lock 1 sandboxed Comparator and axiom whitelist'

lake env leanchecker-paranoid --from-export "$proof" 2>&1 | tee "$out/lock2-paranoid.log"
record 'Lock 2 paranoid Lean kernel'
lake env con-leche --verified --jobs=1 "$proof" 2>&1 | tee "$out/lock3-con-leche.log"
record 'Lock 3 con-leche verified'
lake env con-ron --verified --jobs=1 "$proof" 2>&1 | tee "$out/lock4-con-ron.log"
record 'Lock 4 con-ron verified'

python3 - "$proof" "$out/nanoda.json" <<'PY'
import json
import sys
from pathlib import Path
allowed = json.loads(Path("comparator.json").read_text())["permitted_axioms"]
Path(sys.argv[2]).write_text(json.dumps({
    "use_stdin": False, "export_file_path": sys.argv[1],
    "permitted_axioms": allowed, "unpermitted_axiom_hard_error": True,
    "num_threads": 2, "nat_extension": True, "string_extension": True,
}, indent=2) + "\n")
PY
lake env nanoda_bin "$out/nanoda.json" 2>&1 | tee "$out/lock5-nanoda.log"
lake env lean4lean --import "$proof" 2>&1 | tee "$out/lock5-lean4lean.log"
record 'Lock 5 NanoDa and lean4lean'

(cd "$out" && sha256sum -c SHA256SUMS)
sha256sum -c "$out/source.sha256"
sha256sum -c specification.sha256
{
  printf 'Lean trust-0 build: PASS\nSemantic audits: 7/7 PASS\nFive locks: 5/5 PASS\n'
  cat "$out/isolation.txt"
} | tee "$out/PASS.txt"
