#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

mkdir -p verification/semantic-logs
verdict=verification/semantic-verdict.tsv
printf 'audit\tstatus\tevidence\n' > "$verdict"
trap 'printf "local gate\tFAIL\tSee verification/semantic-logs and command output\n" >> "$verdict"' ERR

sha256sum -c verification/semantic-reviewed.sha256
python3 - <<'PY' | tee verification/semantic-logs/dependencies.log
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess

root = Path(".")
original_hashes = {
    name: digest for digest, name in
    map(str.split, Path("frozen.sha256").read_text().splitlines())
}
original = Path("verification/Specification.original").read_bytes()
challenge = Path("Challenge.lean").read_bytes()
if sha256(original).hexdigest() != original_hashes["MLEST/Specification.lean"]:
    raise SystemExit("Original specification fixture checksum mismatch")
if sha256(challenge).hexdigest() != original_hashes["Challenge.lean"]:
    raise SystemExit("Original challenge checksum mismatch")
_, body = Path("MLEST/Specification.lean").read_bytes().split(b"\n\n", 1)
normalized = b"import Mathlib\n\n" + body.replace(b".belowLevel", b".below")
if normalized != original:
    raise SystemExit("Specification differs beyond the reviewed imports and rename")
print("Original fixture matches after import and name normalization")

manifest = json.loads(Path("lake-manifest.json").read_text())
mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
if mathlib["rev"] != "fc4f59e577feb1a4956671bc04ac18aaaf8cd842":
    raise SystemExit("Unexpected Mathlib revision")
for package in manifest["packages"]:
    revision = package["rev"]
    if package["type"] != "git" or not re.fullmatch(r"[a-f0-9]{40}", revision):
        raise SystemExit(f"Unpinned dependency {package['name']}")
    checkout = root / manifest["packagesDir"] / package["name"]
    actual = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checkout, text=True).strip()
    dirty = subprocess.check_output(["git", "status", "--porcelain", "-uno"], cwd=checkout, text=True)
    if actual != revision or dirty:
        raise SystemExit(f"Dependency checkout differs from manifest: {package['name']}")
    print(package["name"], revision)
PY

lean --version | tee verification/semantic-logs/lean-version.log
grep -Fq 'version 4.36.0' verification/semantic-logs/lean-version.log
if grep -nE '(^|[[:space:]])(sorry|admit)([[:space:]]|$)|^[[:space:]]*(axiom|unsafe|opaque)[[:space:]]' \
    MLEST.lean MLEST/*.lean AuditSemantic.lean; then
  echo 'Unexpected source token'
  exit 1
fi

lake build Challenge MLEST > verification/semantic-logs/build.log 2>&1
for audit in AuditFinal AuditSemantic; do
  lake env lean --trust=0 "$audit.lean" 2>&1 | tee "verification/semantic-logs/$audit.log"
done

python3 - <<'PY'
from pathlib import Path
import re

expected = {
    "MLEST.exists_model", "MLEST.Reference.enlarge_stage",
    "MLEST.Reference.limit_exists", "MLEST.Reference.reference_model_iff",
    "MLEST.Reference.derives_sound", "MLEST.reference_consistent",
    "MLEST.positive_only", "MLEST.Reference.recode", "MLEST.induction_congr",
}
allowed = {"propext", "Classical.choice", "Quot.sound"}
seen = set()
for log in ("AuditFinal", "AuditSemantic"):
    text = Path(f"verification/semantic-logs/{log}.log").read_text()
    if "sorryAx" in text or "declaration uses `sorry`" in text:
        raise SystemExit(f"Admitted proof reported in {log}")
    for line in text.splitlines():
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line)
        if match:
            name, dependencies = match.groups()
            unexpected = set(dependencies.split(", ")) - allowed
            if unexpected:
                raise SystemExit(f"{name} uses unexpected axioms: {sorted(unexpected)}")
            seen.add(name)
if seen != expected:
    raise SystemExit(f"Unexpected axiom report inventory: {sorted(seen ^ expected)}")
PY

printf '%s\n' \
  $'S1\tPASS (local)\tSyntax review and positive_only' \
  $'S2\tPASS (local)\tNormalized original fixture and axiom-by-axiom review' \
  $'S3\tPASS (local)\tStructural coverage, recode and reference_model_iff' \
  $'S4\tPASS (local)\tChecked enlargement, limit and unconditional model theorem' \
  $'S5\tPASS (local)\tFrozen natural-object and induction review, induction_congr' \
  $'S6\tPASS (local)\tPinned dependencies, source hashes and kernel axiom allowlist' \
  $'S7\tPASS (local)\tClassical deduction rule review and checked syntactic consistency' \
  >> "$verdict"
cat "$verdict"
