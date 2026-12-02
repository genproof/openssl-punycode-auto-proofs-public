#!/usr/bin/env bash
# patch/equiv/run_fuzz.sh SECONDS: the three fuzzers at once (ASan+UBSan script, ASan+UBSan name constraints, -O3 script).
. "$(dirname "$0")/env.sh"
# -detect_leaks=0: the real error ring keeps blocks across runs, so the per-run check forks on nearly every run; core.h compares
# every allocation and free call by call instead (mutant m24), and LeakSanitizer still runs at exit.
T=${1:-1800}; cd "$W/fz"; mkdir -p c_san c_nc c_o3 art
A="ASAN_OPTIONS=detect_leaks=1:allocator_may_return_null=1"
env $A ./fz_san -detect_leaks=0 -dict="$E/fz.dict" -max_len=8192 -max_total_time=$T -print_final_stats=1 -artifact_prefix=art/san- c_san seed > log_san.txt 2>&1 &
env $A ./fz_nc_san -detect_leaks=0 -dict="$E/fz_nc.dict" -max_len=2048 -max_total_time=$T -print_final_stats=1 -artifact_prefix=art/nc- c_nc nc_seed > log_nc.txt 2>&1 &
./fz_o3 -dict="$E/fz.dict" -max_len=8192 -max_total_time=$T -print_final_stats=1 -artifact_prefix=art/o3- c_o3 seed > log_o3.txt 2>&1 &
wait
