#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
lean --version
lake --version
# Compile the exact standalone project, then independently elaborate the endpoint.
lake build 2>&1 | tee build.log
lake env lean --trust=0 DEST/HCModel.lean 2>&1 | tee axiom-audit.log
if grep -Eq 'sorryAx|declaration uses .sorry.' build.log axiom-audit.log; then
  echo 'Unexpected sorryAx in proof dependency audit' >&2
  exit 1
fi
