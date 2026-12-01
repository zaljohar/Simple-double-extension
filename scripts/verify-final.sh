#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p verification
rm -f verification/PASS.txt PASS.txt
bash scripts/verify-partial.sh
if [[ ! -f lake-manifest.json ]]; then
  echo 'BLOCKED: resolved dependency manifest absent.' >&2
  exit 1
fi
lake build Challenge
lake env lean --trust=0 AuditFinal.lean 2>&1 | tee verification/final-kernel.log
if grep -Eq 'sorryAx|declaration uses .sorry.|error:' verification/final-kernel.log; then
  echo 'Final kernel audit failed.' >&2
  exit 1
fi
echo 'Local kernel gate completed; independent locks and semantic audits still required.'
