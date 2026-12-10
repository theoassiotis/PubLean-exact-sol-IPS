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
[[ $(uname -s) == Linux ]] || { echo 'Linux is required.' >&2; exit 2; }
run build lake build -Kjobs=2 ExactSolIPS Solution Challenge
run dependency-revisions python3 verification/check.py --dependency-checkouts
project=$PWD
module_path="$project/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)"
mkdir "$logs/modules"
toolchain_prefix=$(lean --print-prefix)
export PATH="$toolchain_prefix/bin:$PATH"
case "$project" in
  /tmp|/tmp/*|/run|/run/*|/home|/home/*|/root|/root/*)
    echo 'Keep this checkout outside the sandbox-masked temporary and home directories.' >&2
    exit 2 ;;
esac
sandbox=(bwrap --unshare-all --die-with-parent --ro-bind / /
  --proc /proc --dev /dev --tmpfs /tmp --tmpfs /home --tmpfs /root --tmpfs /run
  --ro-bind "$toolchain_prefix" "$toolchain_prefix"
  --bind "$logs" "$logs" --clearenv --setenv HOME /tmp
  --setenv PATH "$PATH" --setenv LEAN_NUM_THREADS 2 --chdir "$project")
run sandbox "${sandbox[@]}" -- /bin/true
run challenge "${sandbox[@]}" --setenv LEAN_PATH "$module_path" -- \
  lean -DautoImplicit=false --trust=0 -j1 -R comparators \
    -o "$logs/modules/Challenge.olean" comparators/Challenge.lean
run solution "${sandbox[@]}" --setenv LEAN_PATH "$module_path" -- \
  lean -DautoImplicit=false --trust=0 -j1 -R comparators \
    -o "$logs/modules/Solution.olean" comparators/Solution.lean
run axiom-policy python3 verification/check.py --axiom-log "$logs/solution.log"
mapfile -t targets < <(python3 -c '
import json
cfg = json.load(open("comparators/comparator.json"))
print(*cfg["theorem_names"], *cfg["permitted_axioms"], sep="\n")
')
((${#targets[@]} == 10))
roots=(Quot Quot.mk Quot.lift Quot.ind Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div
  Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList
  Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam
  outParam "${targets[@]}")
export_module() {
  "${sandbox[@]}" --setenv LEAN_PATH "$logs/modules:$module_path" -- \
    leanexport "$1" -- "${roots[@]}" > "$logs/$1.ndjson"
}
run challenge-export export_module Challenge
run solution-export export_module Solution
export COMPARATOR_BWRAP="$project/comparators/cloud-bwrap.sh"
run comparator lake comparator --config comparators/comparator.json \
  --challenge-from-export "$logs/Challenge.ndjson" \
  --solution-from-export "$logs/Solution.ndjson"
grep -Fx 'Your solution is okay!' "$logs/comparator.log"
sha256sum comparators/{Challenge.lean,Solution.lean,comparator.json} \
  "$logs"/{Challenge,Solution}.ndjson > "$logs/hashes.txt"
