#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
out="${1:?Supply an export directory}"
mkdir -p "$out"
out="$(realpath "$out")"
reference="$(mktemp -d "$out/reference.XXXXXX")"
trap 'rm -rf "$reference"' EXIT
mkdir -p "$reference/MLEST"
challenge_hash="$(awk '$2 == "Challenge.lean" {print $1}' frozen.sha256)"
original_hash="$(awk '$2 == "MLEST/Specification.lean" {print $1}' frozen.sha256)"
printf '%s  %s\n' "$challenge_hash" Challenge.lean "$original_hash" verification/Specification.original | sha256sum -c -
python3 - "$reference" <<'PY'
from pathlib import Path
import sys
reference = Path(sys.argv[1])
original = Path("verification/Specification.original").read_text()
imports, _ = Path("MLEST/Specification.lean").read_text().split("\n\n", 1)
normalized = original.replace("import Mathlib\n", imports + "\n", 1).replace(".below", ".belowLevel")
if normalized != Path("MLEST/Specification.lean").read_text():
    raise SystemExit("Unexpected difference between the reference and solution specifications")
(reference / "MLEST/Specification.lean").write_text(normalized)
PY
cp Challenge.lean "$reference/"
cp verification/comparator/ComparatorReference.lean "$reference/"
# Match the built-in and primitive export inventory in Lake 4.36.0.
targets=(
  MLEST.exists_model propext Classical.choice Quot.sound Quot Quot.mk Quot.lift Quot.ind
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land
  Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List
  eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
)
lake build MLEST
lake env bash -c '
    reference="$1"
    out="$2"
    shift 2
    cd "$reference"
    export LEAN_PATH="$reference:$LEAN_PATH"
    lean --trust=0 -o MLEST/Specification.olean MLEST/Specification.lean
    lean --trust=0 -o Challenge.olean Challenge.lean
    lean --trust=0 -o ComparatorReference.olean ComparatorReference.lean
    leanexport ComparatorReference -- "$@" > "$out/challenge.ndjson"
' bash "$reference" "$out" "${targets[@]}"
lake env leanexport MLEST -- "${targets[@]}" > "$out/solution.ndjson"
(cd "$out" && sha256sum challenge.ndjson solution.ndjson > exports.sha256)
