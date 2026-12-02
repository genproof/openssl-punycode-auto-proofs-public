/*
 * openssl-punycode: the rest of the program, in plain C (NOT upstream code).
 *
 * A unit of quickproof.conf (src/shim): it is verified together with crypto/punycode.c and patch/units/packet_ext.c, so
 * nothing here is trusted (the only externals left are malloc/free and the harness environment of quickproof.h).  The same
 * file is linked in native and interpreter runs.
 *
 *   CRYPTO_set_mem_functions, CRYPTO_malloc, CRYPTO_zalloc, CRYPTO_free
 *                   crypto/mem.c of a default build (no crypto-mdebug), with its text, custom allocators included.  Left out:
 *                   the failure report, which needs the per-thread error state.  Each place is marked.
 *   BUF_MEM_grow    crypto/buffer/buffer.c, with the file and line of upstream's calls.  realloc is not in the program, so
 *                   malloc, a copy and free stand in for it, and the secure heap is taken as not initialised.
 *
 * Test knob and counters: the harnesses read and write these, and nothing else does.  In the theorems malloc may fail at
 * every call anyway, so the knob adds no behaviour that a proof does not already cover:
 *   ossl_shim_fail_next      nonzero: the next CRYPTO_zalloc fails (returns NULL without calling malloc) and the knob goes
 *                            back to 0.  Native malloc never fails; this is how native and interpreter runs reach the
 *                            allocation-failure path of WPACKET_init_static_len;
 *   ossl_shim_zalloc_failed  set to 1 whenever CRYPTO_zalloc returns NULL (a law resets it before the call it watches);
 *   ossl_shim_live           blocks returned by CRYPTO_zalloc and not yet passed to CRYPTO_free.
 */
#include <stddef.h>
#include <string.h>
#include "internal/packet.h"

extern void *malloc(size_t n);
extern void free(void *p);

typedef void *(*CRYPTO_malloc_fn)(size_t num, const char *file, int line);
typedef void *(*CRYPTO_realloc_fn)(void *addr, size_t num, const char *file, int line);
typedef void (*CRYPTO_free_fn)(void *addr, const char *file, int line);

void *CRYPTO_malloc(size_t num, const char *file, int line);
void CRYPTO_free(void *str, const char *file, int line);

int ossl_shim_fail_next;
int ossl_shim_zalloc_failed;
long ossl_shim_live;

static int allow_customize = 1;
static CRYPTO_malloc_fn malloc_impl = CRYPTO_malloc;
static CRYPTO_realloc_fn realloc_impl = NULL; /* upstream: CRYPTO_realloc; NULL is that default here */
static CRYPTO_free_fn free_impl = CRYPTO_free;

int CRYPTO_set_mem_functions(CRYPTO_malloc_fn malloc_fn,
    CRYPTO_realloc_fn realloc_fn,
    CRYPTO_free_fn free_fn)
{
    if (!allow_customize)
        return 0;
    if (malloc_fn != NULL)
        malloc_impl = malloc_fn;
    if (realloc_fn != NULL)
        realloc_impl = realloc_fn;
    if (free_fn != NULL)
        free_impl = free_fn;
    return 1;
}

/* crypto/mem.c, without the failure report at its label `err`, which needs the per-thread error state */
void *CRYPTO_malloc(size_t num, const char *file, int line)
{
    void *ptr;

    if (malloc_impl != CRYPTO_malloc) {
        ptr = malloc_impl(num, file, line);
        return ptr;
    }

    if (num == 0)
        return NULL;

    if (allow_customize) {
        /*
         * Disallow customization after the first allocation. We only set this
         * if necessary to avoid a store to the same cache line on every
         * allocation.
         */
        allow_customize = 0;
    }

    ptr = malloc(num);
    return ptr;
}

void *CRYPTO_zalloc(size_t num, const char *file, int line)
{
    void *ret;

    if (ossl_shim_fail_next != 0) {
        ossl_shim_fail_next = 0;
        ret = NULL;
    } else {
        ret = CRYPTO_malloc(num, file, line);
    }
    if (ret != NULL) {
        memset(ret, 0, num);
        ossl_shim_live++;
    } else {
        ossl_shim_zalloc_failed = 1;
    }

    return ret;
}

void CRYPTO_free(void *str, const char *file, int line)
{
    if (str != NULL)
        ossl_shim_live--;
    if (free_impl != CRYPTO_free) {
        free_impl(str, file, line);
        return;
    }

    free(str);
}

/* OPENSSL_realloc(str->data, n): CRYPTO_realloc of crypto/mem.c.  A custom allocator gets upstream's call.  Otherwise
   malloc, a copy and free stand in for realloc: only the bytes before str->length can matter, BUF_MEM_grow zeroes the rest */
static char *buf_realloc(BUF_MEM *str, size_t n)
{
    char *ret;

    if (realloc_impl != NULL)
        return realloc_impl(str->data, n, "crypto/buffer/buffer.c", 95);
    if (str->data == NULL)
        return CRYPTO_malloc(n, "crypto/buffer/buffer.c", 95);
    ret = malloc(n);
    if (ret != NULL) {
        memcpy(ret, str->data, str->length);
        free(str->data);
    }
    return ret;
}

/* crypto/buffer/buffer.c, for a secure heap that is not initialised: CRYPTO_secure_malloc is then CRYPTO_malloc, and
   CRYPTO_secure_clear_free is OPENSSL_cleanse and CRYPTO_free */
static char *sec_alloc_realloc(BUF_MEM *str, size_t len)
{
    char *ret;

    ret = CRYPTO_malloc(len, "crypto/buffer/buffer.c", 60);
    if (str->data != NULL) {
        if (ret != NULL) {
            memcpy(ret, str->data, str->length);
            memset(str->data, 0, str->length);
            CRYPTO_free(str->data, "crypto/buffer/buffer.c", 64);
            str->data = NULL;
        }
    }
    return ret;
}

/* crypto/buffer/buffer.c */
size_t BUF_MEM_grow(BUF_MEM *str, size_t len)
{
    char *ret;
    size_t n;

    if (str->length >= len) {
        str->length = len;
        return len;
    }
    if (str->max >= len) {
        if (str->data != NULL)
            memset(&str->data[str->length], 0, len - str->length);
        str->length = len;
        return len;
    }
    /* This limit is sufficient to ensure (len+3)/3*4 < 2**31; upstream also raises an error here */
    if (len > 0x5ffffffc)
        return 0;
    n = (len + 3) / 3 * 4;
    if ((str->flags & 0x01)) /* BUF_MEM_FLAG_SECURE */
        ret = sec_alloc_realloc(str, n);
    else
        ret = buf_realloc(str, n);
    if (ret == NULL) {
        len = 0;
    } else {
        str->data = ret;
        str->max = n;
        memset(&str->data[str->length], 0, len - str->length);
        str->length = len;
    }
    return len;
}
