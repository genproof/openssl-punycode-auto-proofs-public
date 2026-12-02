#!/usr/bin/env bash
# patch/equiv/run_exh.sh: the exhaustive runs of exh.c, two processes at a time, logs in $W/t/exhlog.
. "$(dirname "$0")/env.sh"
cd "$W/t"; mkdir -p exhlog
run() { for p in 0 1; do ( ./exh $1 $p 2 > exhlog/$1.$p.log 2>&1; echo "rc=$?" >> exhlog/$1.$p.log ) & done; wait; }
for m in ${*:-fail a2u3 a2upre a2udot dec4 decalpha a2u4}; do run $m; done
