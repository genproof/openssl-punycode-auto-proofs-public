#!/usr/bin/env bash
# patch/equiv/setup.sh: pristine upstream at COMMIT and the builds the tests link against, in $W:
#   ossl-repo  build-rel (upstream, release)  build-asan (upstream, clang ASan+UBSan+coverage)  build-dbg (upstream, --debug)
#   build-pat (the patched library: mkpatched.sh)  var/ (the sources for the machine-code comparison)
# Plain `make`: `make build_libs build_programs` races with itself under -j.
set -eu
. "$(dirname "$0")/env.sh"
mkdir -p "$W"; cd "$W"
[ -d ossl-repo ] || { git clone -q --filter=blob:none --no-checkout https://github.com/openssl/openssl.git ossl-repo
  git -C ossl-repo fetch -q --depth 1 origin $COMMIT; git -C ossl-repo checkout -q $COMMIT; }
tree() { [ -d "$1" ] || { mkdir "$1"; git -C ossl-repo archive HEAD | tar -x -C "$1"; }; }
tree build-rel; (cd build-rel; [ -f apps/openssl ] || { ./Configure linux-x86_64 no-asm no-shared > configure.log 2>&1; make -j$JOBS > make.log 2>&1; })
tree build-asan; (cd build-asan; [ -f libcrypto.a ] || { CC=$CLANG ./Configure linux-x86_64 no-asm no-shared no-tests enable-asan enable-ubsan -O1 -g -fno-omit-frame-pointer -fsanitize=fuzzer-no-link > configure.log 2>&1; make -j$JOBS build_libs > make.log 2>&1; })
tree build-dbg; (cd build-dbg; [ -f libcrypto.a ] || { ./Configure linux-x86_64 no-asm no-shared --debug > configure.log 2>&1; make -j$JOBS build_libs > make.log 2>&1; })
mkdir -p var; python3 "$E/mkvariants.py" ossl-repo/crypto/punycode.c var
"$E/mkpatched.sh" notest
