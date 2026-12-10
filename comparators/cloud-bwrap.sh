#!/usr/bin/env bash
set -euo pipefail

# Lake 4.35 expects /run/user to exist. Mask /run before Lake masks /run/user
# so that Bubblewrap can create the latter on the private mount.
args=()
while (($#)); do
  if [[ $1 == -- ]]; then
    args+=("$@")
    break
  fi
  if [[ $1 == --tmpfs && ${2:-} == /run/user ]]; then
    args+=(--tmpfs /run)
  fi
  args+=("$1")
  shift
done
exec bwrap "${args[@]}"
