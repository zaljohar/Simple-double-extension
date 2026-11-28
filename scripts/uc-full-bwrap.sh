#!/usr/bin/env bash
# Retain the normal Comparator sandbox inside an already isolated network namespace.
set -euo pipefail
parent_net="$(dirname "$0")/../uc-full-five-lock-evidence/comparator-parent-netns.txt"
test -s "$parent_net"
test "$(readlink /proc/self/ns/net)" != "$(cat "$parent_net")"

args=()
while (($#)); do
  case "$1" in
    --tmpfs)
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
