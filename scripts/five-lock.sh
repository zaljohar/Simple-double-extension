#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p verification
rm -f verification/PASS.txt PASS.txt
printf 'lock\tstatus\treason\n' > verification/verdict.tsv
printf '%s\n' \
  $'1 Comparator+Mathlib\tNOT_RUN\tOfficial comparator harness not installed/configured' \
  $'2 leanchecker-paranoid\tNOT_RUN\tOfficial checker not installed/configured' \
  $'3 con-leche\tNOT_RUN\tOfficial checker not installed/configured' \
  $'4 con-ron\tNOT_RUN\tOfficial checker not installed/configured' \
  $'5 NanoDa+lean4lean\tNOT_RUN\tOfficial checker not installed/configured' >> verification/verdict.tsv
cat verification/verdict.tsv
exit 1
