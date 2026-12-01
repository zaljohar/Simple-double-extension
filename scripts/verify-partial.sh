#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p verification
rm -f verification/PASS.txt PASS.txt
sha256sum -c frozen.sha256
if grep -nE '(^|[[:space:]])(sorry|admit)([[:space:]]|$)|^[[:space:]]*(axiom|unsafe|opaque)[[:space:]]' MLEST.lean MLEST/*.lean; then
  echo 'Forbidden source token found. Investigate before verification.' >&2
  exit 1
fi
echo 'Source scan passed (not a proof check).'
if ! command -v lake >/dev/null || ! command -v lean >/dev/null; then
  echo 'BLOCKED: Lean and/or Lake not installed.' >&2
  exit 1
fi
lean --version | tee verification/lean-version.txt
lake --version | tee verification/lake-version.txt
lake build 2>&1 | tee verification/build.log
lake env lean --trust=0 AuditPartial.lean 2>&1 | tee verification/partial-axioms.log
if grep -Eq 'sorryAx|declaration uses .sorry.|error:' verification/partial-axioms.log; then
  echo 'Draft audit failed.' >&2
  exit 1
fi
echo 'Intermediate build/check only; run verify-final.sh for endpoint checks.'
