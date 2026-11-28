#!/usr/bin/env bash
set -euo pipefail

# The parent entered an empty network namespace before starting Comparator.
# Keep its Bubblewrap mounts and process isolation and reuse that namespace.
record="$(dirname "$0")/../five-lock-evidence/comparator-parent-netns.txt"
test -s "$record"
test "$(readlink /proc/self/ns/net)" != "$(cat "$record")"
args=()
while (($#)); do
  case "$1" in
    --tmpfs)
      # Some container roots omit these paths. There is nothing to mask.
      if [[ ("$2" == /root || "$2" == /run/user) && ! -e "$2" && ! -L "$2" ]]; then
        shift 2
        continue
      fi
      args+=("$1" "$2")
      shift 2
      ;;
    --unshare-all)
      args+=("$1" --share-net)
      shift
      ;;
    --)
      args+=("$@")
      break
      ;;
    *)
      args+=("$1")
      shift
      ;;
  esac
done
exec bwrap "${args[@]}"
