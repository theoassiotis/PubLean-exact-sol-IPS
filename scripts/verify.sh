#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
mkdir -p .lake/release-verification
logs=$(mktemp -d "$PWD/.lake/release-verification/run.XXXXXX")
trap 'status=$?; printf "overall\t%s\n" "$status" >> "$logs/status.tsv"' EXIT
run() {
  local label=$1 status=0
  shift
  printf '%q ' "$@" > "$logs/$label.command"
  printf '\n' >> "$logs/$label.command"
  "$@" > "$logs/$label.log" 2>&1 || status=$?
  printf '%s\t%d\n' "$label" "$status" | tee -a "$logs/status.tsv"
  tail -n 10 "$logs/$label.log"
  return "$status"
}
check_environment() {
  python3 -c 'import sys; assert sys.version_info >= (3,11), "Python 3.11 or newer required"'
  [[ $(cat lean-toolchain) == leanprover/lean4:v4.35.0 ]]
  [[ $(lean --githash) == eb6cafb7290e8bd5f2937522d8d804f58f02bafc ]]
}
echo "Verification evidence: $logs"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
run environment check_environment
run source-snapshot python3 verification/check.py
run source-record cp verification/source.json "$logs/source.json"
run production-build lake build -Kjobs=2 ExactSolIPS IPSReceiving Check Solution
run dependency-revisions python3 verification/check.py --dependency-checkouts
run statement-and-axiom-check lake env lean --trust=0 -j1 verification/Check.lean
run axiom-policy python3 verification/check.py --axiom-log "$logs/statement-and-axiom-check.log"
