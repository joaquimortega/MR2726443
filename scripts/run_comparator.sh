#!/usr/bin/env bash
# Run the comparator from the root of the paper, with a memory cap, under the lock common to all
# projects of the machine and the build lock of the paper. Log: comparator/last_run.log.
# Adapted from MR2956935 (Apache-2.0).
# The exported files (about 1 GB) go to .lake/comparator-tmp, on disk: /tmp is often in memory. They are
# deleted at the end, also when the run is killed.
# COMPARATOR_MEM is the memory cap (default 12G), COMPARATOR_FREE the GB that must be available.
set -uo pipefail
PROJECT="${PROJECT:-$(basename "$(git rev-parse --path-format=absolute --git-common-dir | xargs dirname)")}"
dir="$(cd "$(dirname "$0")" && pwd)"; log=comparator/last_run.log
tmp="$PWD/.lake/comparator-tmp/$$"; mkdir -p "$tmp"; trap 'rm -rf "$tmp"' EXIT; trap 'exit 130' INT TERM HUP
run() {  # run CONFIG
  ( exec 8>/tmp/papers-lean-comparator.lock 9>"/tmp/$PROJECT-lean-build.lock"
    while :; do  # the locks are released while there is not enough memory
      flock 8; flock 9
      [ "$(awk '/MemAvailable/{print int($2/1048576)}' /proc/meminfo)" -ge "${COMPARATOR_FREE:-14}" ] && break
      flock -u 9; flock -u 8; sleep 30
    done
    systemd-run --user --scope -q -p MemoryMax="${COMPARATOR_MEM:-12G}" -p MemorySwapMax=0 nice -n 19 \
      env TMPDIR="$tmp" LEAN_NUM_THREADS=2 COMPARATOR_BWRAP="$dir/bwrap-pkgs" lake comparator --config "$1" ) 2>&1
}
run comparator/config.json > "$log"; code=$?; tail -2 "$log"; echo "exit $code"; exit $code
