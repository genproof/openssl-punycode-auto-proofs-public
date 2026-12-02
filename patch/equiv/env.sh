# patch/equiv/env.sh: sourced by the scripts here.  W: the work directory (builds and corpora, outside the repository);
# CLANG: a clang with libFuzzer; JOBS: at most this many CPU-heavy processes.
E=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
REPO=${REPO:-$(cd "$E/../.." && pwd)}
W=${W:-$REPO/../equiv-work}
CLANG=${CLANG:-clang}
JOBS=${JOBS:-3}
COMMIT=c8bd5a57108599ac650bbae77fcabe3109dab2e8   # openssl-3.6.5
# Two lanes.  C1 is upstream, C2 is C1 with Patch 1 (osslpatch.py --no-fix), C3 is C2 with Patch 2 (this repository's code).
#   c2: C2 against C1: nothing may differ except the known differences.  lane.sh runs a script here, in a work directory of its own.
#   c3 (default): C3 against C1: the same, except D1, where C3 must act as C1 on the input with the prefixes in lowercase.
LANE=${LANE:-c3}
PUNY=$REPO/crypto/punycode.c; LANEFL=
if [ "$LANE" = c2 ]; then PUNY=$W/var/punycode_C2.c; LANEFL=-DLANE_C2; fi
SANFL="-O1 -g -fno-omit-frame-pointer -fsanitize=address,undefined -fno-sanitize-recover=all -fsanitize=fuzzer-no-link"
export REPO W LANE PUNY LANEFL
real_flags() { # real_flags BUILD: the preprocessor flags of a release library build
  echo "-DNDEBUG -DOPENSSL_BUILDING_OPENSSL -DOPENSSL_USE_NODELETE -DL_ENDIAN -DOPENSSL_PIC -I$1/include -I$1 -I$1/crypto -I$1/crypto/x509 -I$1/providers/common/include"
}
