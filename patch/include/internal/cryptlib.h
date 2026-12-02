/*
 * openssl-punycode: header shim for OpenSSL's include/internal/cryptlib.h (NOT upstream's file), as
 * included by patch/units/packet_ext.c (the verbatim WPACKET functions of crypto/packet.c).
 *
 * Those functions need the allocation macros OPENSSL_zalloc and OPENSSL_free (include/openssl/crypto.h.in, verbatim),
 * OPENSSL_FILE and OPENSSL_LINE (include/openssl/macros.h, verbatim: the file and line of the call reach the allocator) and
 * SIZE_MAX.  CRYPTO_zalloc and CRYPTO_free are patch/shim/ossl_shim.c's (crypto/mem.c).
 */
#ifndef OSSL_SHIM_INTERNAL_CRYPTLIB_H
#define OSSL_SHIM_INTERNAL_CRYPTLIB_H

#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include "internal/common.h"

#ifndef OPENSSL_FILE
#ifdef OPENSSL_NO_FILENAMES
#define OPENSSL_FILE ""
#define OPENSSL_LINE 0
#else
#define OPENSSL_FILE __FILE__
#define OPENSSL_LINE __LINE__
#endif
#endif

void *CRYPTO_zalloc(size_t num, const char *file, int line);
void CRYPTO_free(void *ptr, const char *file, int line);

#define OPENSSL_zalloc(num) \
    CRYPTO_zalloc(num, OPENSSL_FILE, OPENSSL_LINE)
#define OPENSSL_free(addr) \
    CRYPTO_free(addr, OPENSSL_FILE, OPENSSL_LINE)

#endif
