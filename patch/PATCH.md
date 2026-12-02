# The code under test and its two patches

The verified source is upstream OpenSSL 3.6.5 (commit c8bd5a57108599ac650bbae77fcabe3109dab2e8; `crypto/punycode.c`
is identical in openssl-4.0.3 and in master 2506f1fc323b of 2026-10-12), which is C1, plus four things, all in `patch/`.  Patch 1 gives
C2, the code in a form VST can reason about, and must not change observable behaviour.  Patch 2 gives C3, the code to be proved: it
holds what the specs need, the bug fix D1.  [LEDGER.md](LEDGER.md) gives the evidence hunk by hunk.  None of this is proved.

1. the header shim `patch/include/`: the declarations `crypto/punycode.c` and the WPACKET functions need, instead of
   OpenSSL's own headers (upstream's `include/crypto/punycode.h` is used as it is);
2. the WPACKET functions `patch/units/packet_ext.c`: the ten functions of `crypto/packet.c` (and its macros `GETBUF`,
   `DEFAULT_BUF_SIZE`) that `ossl_a2ulabel` reaches, copied byte for byte, each under a `#line` that keeps upstream's file and
   line (`patch/extract.py --check TREE` compares the whole file, and the verbatim parts of the shim, with upstream);
3. the shim unit `patch/shim/ossl_shim.c`: the allocator and `BUF_MEM_grow`, verified with the code;
4. the patch `patch/osslpatch.py`: two edits that VST needs, and one bug fix, D1 (`--no-fix` leaves D1 out, which gives C2).  Every
   changed line carries a `quickproof:` comment that gives the original.  `crypto/punycode.c` in this repository is upstream's file
   after this patch.

## How the patched library links

The units clightgen takes form one object that exports only `ossl_a2ulabel` and `ossl_punycode_decode`, and that object replaces
upstream's `punycode.o` (`patch/equiv/mkpatched.sh`).  `crypto/packet.c`, `crypto/mem.c`, `crypto/buffer/buffer.c` and the rest
of the library stay upstream's objects, so `ssl/` and the DER encoders keep calling upstream's WPACKET functions.  Only
`ossl_a2ulabel` reaches the unit's copies, always on a static WPACKET.

## The header shim

OpenSSL's headers need `./Configure` and pull in most of the library.  The shim declares only what the units touch, with the
definitions of a Linux x86_64 release build of 3.6.5:

- `openssl/e_os2.h`: `ossl_inline` is `inline` (upstream's definition for a C99 compiler);
- `internal/common.h`: `ossl_likely`/`ossl_unlikely`, `ossl_assert`, `HAS_PREFIX`, `HAS_CASE_PREFIX` (for D1), verbatim.  The build
  is upstream's default, `-DNDEBUG`, and the shim refuses to compile without it.  The program has no C library but malloc and free
  and `quickproof/libc/libc.c`, so `strlen`, `strchr`, `strncmp` and `OPENSSL_strncasecmp` are here too, in plain C, static: they
  are private to the unit that calls them, and rename macros point the calls at them;
- `internal/cryptlib.h`: `OPENSSL_zalloc`, `OPENSSL_free`, `OPENSSL_FILE`, `OPENSSL_LINE`, verbatim;
- `internal/packet.h`: `struct buf_mem_st`/`BUF_MEM`, `struct wpacket_sub`, `struct wpacket_st`, the prototypes of the WPACKET
  functions under test and `WPACKET_put_bytes_u8`, verbatim except one change: the bit-field `unsigned int endfirst : 1;` is a
  plain `unsigned int endfirst;` (VST 2.15 has no bit-fields).  The WPACKET code only stores 0 or 1 in it and only tests it for
  zero, and the layout is the same: `WPACKET` is 56 octets in both, and `endfirst` is the low bit of octet 48.

## The shim unit (`patch/shim/ossl_shim.c`)

| function | what |
|---|---|
| `CRYPTO_set_mem_functions`, `CRYPTO_malloc`, `CRYPTO_zalloc`, `CRYPTO_free` | `crypto/mem.c` of a default build, custom allocators included.  Left out: the failure report |
| `BUF_MEM_grow` | `crypto/buffer/buffer.c`, with upstream's file and line.  malloc, a copy and free stand in for `realloc`, which the program does not have, and the secure heap is taken as not initialised |

Test knob and counters, which the harnesses read and write: `ossl_shim_fail_next` (nonzero: the next `CRYPTO_zalloc` fails),
`ossl_shim_zalloc_failed` (set when `CRYPTO_zalloc` returns NULL), `ossl_shim_live` (blocks allocated and not freed).  `memcpy`,
and `memset` are the framework's `quickproof/libc/libc.c`.

## The patch (`patch/osslpatch.py`)

In `ossl_a2ulabel`, the two `goto end` (a label that does not decode; a code point above 0x10FFFF) become `break` out of the
label loop: the first directly, the second out of the loop over the label's code points and then, by an added
`if (result == -1) break;`, out of the label loop; the final `WPACKET_put_bytes_u8(&pkt, '\0')` is guarded by `result != -1`; there
is no label `end:`.  VST has no rule for `goto`.

After `result = -1;` the original jumps to `end:`, which only runs `WPACKET_cleanup(&pkt)` and returns.  The first `break` leaves
the `while (1)` loop directly; the second leaves the `for` loop, and the added test (true exactly then: `result` is set to -1
only on these two paths, and is 1 or 0 otherwise) leaves the `while (1)` loop.  After the loop, `result != -1` skips the NUL that
the original skipped by jumping over it.  Nothing else runs on either path.  `osslpatch.py` refuses an edit that moves
`ossl_assert(out != NULL)` from upstream's line, since a debug build prints it.

In `ossl_punycode_decode`, the `memmove` that opens a slot in the `unsigned int` output array becomes a loop of typed element copies,
backwards.  The framework's `memmove` copies octets, VST has no `memmove`, and nothing relates octet copies to the array's cells.
`0 <= i <= written_out < max_out` holds at this point, so both ranges are inside the array.  `memmove` moves elements `i .. written_out - 1`
up by one element as if through a temporary, and copying them one by one from the top down reads each source element before it is
overwritten, so it stores the same values in the same places.  The copied elements are the output so far, all written, so no
uninitialised value is involved.  The loop takes the two lines of the `memmove`.

D1, Patch 2, in `ossl_a2ulabel`: `HAS_PREFIX(inptr, "xn--")` becomes upstream's own `HAS_CASE_PREFIX(inptr, "xn--")`, so a label that starts
with `XN--`, `Xn--` or `xN--` is decoded as an A-label instead of being copied unchanged (RFC 5890 section 2.3.1: the prefix is case
independent).  On that trigger the result is upstream's result for the same input with the prefix in lowercase.  The only library
caller is `nc_email_eai` in `crypto/x509/v3_ncons.c`, so D1 reaches email name constraints checked against an SmtpUTF8Mailbox.

## What differs

D1 is the intended difference, in Patch 2.  The known differences of Patch 1, with the exact triggers, are in [LEDGER.md](LEDGER.md):

1. a failed allocation of the `WPACKET_SUB`: upstream's failure report is not there;
2. a custom allocator installed with upstream's `CRYPTO_set_mem_functions` is not used for that one allocation;
3. `BUF_MEM_grow` in the unit: not reachable in the patched library;
4. the knob and counters, private in the library object;
5. the framework's `memcpy` and `memset`, private in the library object.

## Evidence

`patch/equiv/`, described in [LEDGER.md](LEDGER.md), compares the two builds in one process against the real library.

`patch/difftest.sh [N] [SEEDS]` is the older differential test.  Its builds share the shim's allocator, so it cannot see the
allocator or the error queue.  It runs inside a QuickProof workspace that holds this project as `projects/openssl-punycode` (see
its first comment).  R: unmodified `crypto/punycode.c` and the whole `crypto/packet.c`, against OpenSSL's real headers; O: unmodified
`crypto/punycode.c` and `packet_ext.c` against the shim; I: C2's `crypto/punycode.c` (`osslpatch.py --no-fix`), against the shim; P: the
whole patch, against the shim.  The driver draws N calls per seed from `env/gen.h` and prints the result and a hash of the whole
output of every call.  Checks: R = O, O = I, and P ~ O: on a call with a prefix not in lowercase, P gives what O gives with the prefix
in lowercase, and every other line is identical.  The same under gcc -O1 with ASan/UBSan, and P compiled by CompCert's ccomp.
