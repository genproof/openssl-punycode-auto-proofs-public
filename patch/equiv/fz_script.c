/* libFuzzer target: a script of calls in one process, U, V, H and P in lockstep (core.h).  The buffers carry over
 * from call to call (stale contents after a failure are compared whole); outlen and the array bound are drawn at the
 * boundaries of what the input needs, from a dry run; the error queue and the allocator are checked per call. */
#include "core.h"
#define SHADOW (1u << 18)
static unsigned char *shadow;   /* bytes the next a2ulabel buffer starts with */
static unsigned int *dshadow;

int LLVMFuzzerInitialize(int *argc, char ***argv)
{
    size_t i;
    (void)argc; (void)argv;
    core_init();
    shadow = malloc(SHADOW);
    dshadow = malloc(SHADOW * sizeof(unsigned int));
    for (i = 0; i < SHADOW; i++) { shadow[i] = 0x5A ^ (unsigned char)i; dshadow[i] = 0xA5A5A5A5u ^ (unsigned int)i; }
    return 0;
}

/* the extent of the output of the call on a roomy buffer */
static size_t a2u_need(const char *s, size_t n, size_t room)
{
    unsigned char *a = malloc(room), *b = malloc(room);
    size_t i, need = 0;
    char *in = malloc(n + 1);
    memcpy(in, s, n); in[n] = 0;
    memset(a, 0x11, room); memset(b, 0xEE, room);
    V_ossl_a2ulabel(in, (char *)a, room);
    V_ossl_a2ulabel(in, (char *)b, room);
    for (i = room; i > 0; i--)
        if (a[i - 1] != 0x11 || b[i - 1] != 0xEE) { need = i; break; }
    free(a); free(b); free(in);
    return need;
}

int LLVMFuzzerTestOneInput(const uint8_t *d, size_t sz)
{
    size_t pos = 0;
    int ops = 0;

    while (pos + 3 <= sz && ops < 12) {
        unsigned c = d[pos], ctl = d[pos + 1], ctl2 = d[pos + 2];
        size_t len;

        pos += 3; ops++;
        if (c & 0x80) {   /* a long input: two length bytes */
            if (pos + 2 > sz) break;
            len = (size_t)d[pos] | ((size_t)d[pos + 1] << 8);
            pos += 2;
        } else {
            if (pos + 1 > sz) break;
            len = d[pos++];
        }
        if (len > sz - pos) len = sz - pos;
        if (c & 1) {
            /* ossl_punycode_decode */
            const char *s = (const char *)d + pos;
            unsigned int full = (unsigned int)len + 2, maxout, n = 0;
            int null_out, r;
            size_t cap;
            {
                unsigned int *t = malloc(full * sizeof(unsigned int)), o = full;
                char *in = malloc(len ? len : 1);
                memcpy(in, s, len);
                r = V_ossl_punycode_decode(in, len, t, &o);
                n = r == 1 ? o : 0;
                free(t); free(in);
            }
            switch (ctl & 15) {
            case 0: maxout = 0; break;
            case 1: maxout = 1; break;
            case 2: maxout = 2; break;
            case 3: maxout = n ? n - 1 : 0; break;
            case 4: maxout = n; break;
            case 5: maxout = n + 1; break;
            case 6: maxout = ctl2; break;
            case 7: maxout = ctl2 * 8 + (ctl >> 4); break;
            case 8: maxout = 512; break;
            case 9: maxout = 511; break;
            case 10: maxout = 513; break;
            case 11: maxout = n / 2; break;
            default: maxout = full; break;
            }
            cap = maxout;
            null_out = maxout == 0 && (c & 2);
            check_dec(s, len, null_out, maxout, cap, dshadow, dshadow);
        } else {
            /* ossl_a2ulabel */
            char *s = malloc(len + 1);
            size_t room = len * 4 + 32, need, outlen, cap, n;
            int null_out = (c & 0x70) == 0x70;
            unsigned long fa = (c & 0x0E) == 0x0E ? 1 : (c & 0x0E) == 0x0C ? 3 : (c & 0x0E) == 0x0A ? ~0ul : 0;
            memcpy(s, d + pos, len); s[len] = 0;
            n = strlen(s);
            need = a2u_need(s, n, room);
            switch (ctl & 15) {
            case 0: outlen = 0; break;
            case 1: outlen = 1; break;
            case 2: outlen = 2; break;
            case 3: outlen = need ? need - 1 : 0; break;
            case 4: outlen = need; break;
            case 5: outlen = need + 1; break;
            case 6: outlen = ctl2; break;
            case 7: outlen = need > ctl2 ? need - ctl2 : 0; break;
            case 8: outlen = need / 2; break;
            case 9: outlen = 256; break;
            case 10: outlen = 255; break;
            case 11: outlen = (size_t)-1; break;
            case 12: outlen = (size_t)-1 - ctl2; break;
            case 13: outlen = ((size_t)1 << 32) + ctl2; break;
            default: outlen = room; break;
            }
            /* the buffer really has room for what can be written when outlen is an enormous bound */
            cap = outlen > room ? room : outlen;
            if (cap > SHADOW) cap = SHADOW;
            check_a2u(s, n, null_out, outlen, cap, shadow, fa, shadow);
            free(s);
        }
        pos += len;
    }
    return 0;
}
