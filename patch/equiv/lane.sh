#!/usr/bin/env bash
# patch/equiv/lane.sh SCRIPT [ARGS]: SCRIPT of patch/equiv in the c2 lane: a work directory of its own under $W, sharing the upstream
# builds.  It compares C1 with C2, where nothing may differ except the known differences.
set -eu
. "$(dirname "$0")/env.sh"
B=$W/lane-c2; mkdir -p "$B"
for d in ossl-repo build-rel build-asan build-dbg corpora; do [ -e "$W/$d" ] && ln -sfn "$W/$d" "$B/$d"; done
s=$1; shift
LANE=c2 W=$B exec "$E/$s" "$@"
