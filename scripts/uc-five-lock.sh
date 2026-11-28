#!/usr/bin/env bash
# This pipeline checks ONLY the new conditional theorem targets.
# It never certifies RankFramesExist or the full relative-consistency theorem.
set -euo pipefail
cd "$(dirname "$0")/.."
export LC_ALL=C.UTF-8 LEAN_ABORT_ON_PANIC=1
out="$PWD/uc-five-lock-evidence"
mkdir -p "$out"
rm -f "$out"/{PARTIAL_PASS.txt,FULL_PASS.txt,verdict.tsv}
exec > >(tee "$out/run.log") 2>&1
printf 'lock\tresult\tscope\n' > "$out/verdict.tsv"
record() { printf '%s\t%s\tconditional targets only\n' "$1" "$2" | tee -a "$out/verdict.tsv"; }
trap 'rc=$?; if ((rc != 0)); then echo "BLOCKED OR FAILED (exit $rc). No complete certification."; fi' EXIT
sha256sum -c uc-specification.sha256
sha256sum -c baseline.sha256
if grep -En '\b(sorry|admit|sorryAx)\b|^[[:space:]]*(axiom|constant)[[:space:]]' DEST/UniversalCollection*.lean UCSolution.lean UCVerificationAudit.lean; then
  echo 'Forbidden proof placeholder or custom axiom in new solution.' >&2
  exit 1
fi
lean --version | tee "$out/toolchain.txt"
grep -F 'version 4.36.0' "$out/toolchain.txt"
lake --version | tee -a "$out/toolchain.txt"
prefix="$(lean --print-prefix)"
for bin in leanexport leanchecker leanchecker-paranoid con-leche con-ron nanoda_bin lean4lean; do
  test -x "$prefix/bin/$bin" || { echo "Missing checker $bin"; exit 1; }
done
sha256sum DEST/UniversalCollection*.lean UCChallenge.lean UCSolution.lean UCVerificationAudit.lean uc-comparator.json scripts/uc-* > "$out/source.sha256"
lake build UCSolution UCChallenge 2>&1 | tee "$out/build.log"
lake env lean --trust=0 UCVerificationAudit.lean 2>&1 | tee "$out/axiom-audit.log"
python3 scripts/uc-audit.py "$out/axiom-audit.log"
record 'Native Lean and axiom audit' PASS
mapfile -t targets < <(python3 -c 'import json; print("\n".join(json.load(open("uc-comparator.json"))["theorem_names"]))')
targets=(Quot Quot.mk Quot.lift Quot.ind "${targets[@]}" propext Classical.choice Quot.sound Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
for mod in UCChallenge UCSolution; do
  lake env leanexport "$mod" -- "${targets[@]}" > "$out/$mod.ndjson" 2> "$out/$mod-export.log"
  test -s "$out/$mod.ndjson"
done
cp "$out/UCSolution.ndjson" "$out/Proof.ndjson"
(cd "$out" && sha256sum UCChallenge.ndjson UCSolution.ndjson Proof.ndjson > SHA256SUMS && sha256sum -c SHA256SUMS)
args=()
if [[ "${DEST_ALLOW_NO_SANDBOX:-0}" == 1 ]]; then
  args+=(--inadvisably-no-sandbox)
  echo 'REDUCED ISOLATION: explicitly opted out of Comparator sandbox' | tee "$out/isolation.txt"
else
  command -v bwrap >/dev/null
  echo 'Comparator sandbox enabled' | tee "$out/isolation.txt"
fi
lake comparator --config=uc-comparator.json --challenge-from-export="$out/UCChallenge.ndjson" --solution-from-export="$out/Proof.ndjson" --paranoid "${args[@]}" 2>&1 | tee "$out/comparator.log"
for kernel in 'Lean default' 'Lean paranoid' con-leche con-ron nanoda lean4lean; do
  grep -Fx "$kernel kernel accepts the solution" "$out/comparator.log"
done
grep -Fx 'Your solution is okay!' "$out/comparator.log"
record '1 Comparator + Mathlib' PASS
proof="$out/Proof.ndjson"
lake env leanchecker-paranoid --from-export "$proof" 2>&1 | tee "$out/lock2.log"
record '2 leanchecker-paranoid' PASS
lake env con-leche --verified --jobs=1 "$proof" 2>&1 | tee "$out/lock3.log"
record '3 con-leche' PASS
lake env con-ron --verified --jobs=1 "$proof" 2>&1 | tee "$out/lock4.log"
record '4 con-ron' PASS
python3 - "$proof" "$out/nanoda.json" <<'PY'
import json,sys
from pathlib import Path
Path(sys.argv[2]).write_text(json.dumps({'use_stdin':False,'export_file_path':sys.argv[1],'permitted_axioms':['propext','Classical.choice','Quot.sound'],'unpermitted_axiom_hard_error':True,'num_threads':2,'nat_extension':True,'string_extension':True},indent=2)+'\n')
PY
lake env nanoda_bin "$out/nanoda.json" 2>&1 | tee "$out/lock5-nanoda.log"
lake env lean4lean --import "$proof" 2>&1 | tee "$out/lock5-lean4lean.log"
record '5 NanoDa + lean4lean' PASS
(cd "$out" && sha256sum -c SHA256SUMS)
sha256sum -c "$out/source.sha256"
sha256sum -c uc-specification.sha256
printf 'Conditional theorem targets: all five locks passed.\nFULL RESULT NOT CERTIFIED: RankFramesExist is not proved in Lean.\nSeven full semantic audits and independent adversarial review not certified.\n' | tee "$out/PARTIAL_PASS.txt"
