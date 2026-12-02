# Behaviour-equivalence ledger of the patches

One row per difference between the three stages of the code: every hunk of `crypto/punycode.c`, every line of `patch/include/` and
`patch/units/` that is not upstream's, every function of `patch/shim/ossl_shim.c`, and the build.

- **C1**: upstream OpenSSL 3.6.5 (c8bd5a571085), built with the same flags as `quickproof.conf`: `-DNDEBUG`, which is also upstream's
  default.
- **C2**: C1 with Patch 1, the VST-compatible code.  It must behave as C1, except for the known differences listed here.
- **C3**: C2 with Patch 2, the code the theorems are about.  It must behave as C2, except for the fix D1 at its trigger.

Builds compared, all in one process (`patch/equiv/core.h`):

- **U**: upstream's `crypto/punycode.c` on the real `libcrypto`;
- **V**: the patched build: the units clightgen takes (`crypto/punycode.c`, `patch/units/packet_ext.c`, `patch/shim/ossl_shim.c`,
  `quickproof/libc/libc.c`) against `patch/include/`, in one object, on the default allocator;
- **H**: V with custom allocators installed, so that file and line compare with the real library;
- **P**: the stage's `crypto/punycode.c` on the real headers and `libcrypto`.

Two lanes run the same tests (`patch/equiv/env.sh`, `lane.sh`):

- **C1 against C2** (`lane.sh SCRIPT`): P, V and H must equal U on every input, except the known differences.
- **C2 against C3** (the default): the build under test is C3, and the reference stays U, the first lane's C1.  Off D1's trigger P, V and H
  must equal U on the same input.  On it they must equal U on the input with the prefixes in lowercase (`norm` in `core.h`).  With the
  first lane this gives C3 against C2.  `cmp_all.sh` also compares C2 with C3 directly, function by function, in machine code.

`patch/equiv/mkpatched.sh` builds the patched library: V's object, exporting only `ossl_a2ulabel` and `ossl_punycode_decode`, in
place of upstream's `punycode.o`.

Verdicts:

- `identical`: identical machine code at -O3 for gcc 15 and clang 23 after normalising addresses, in the configuration named.  It
  settles that compiler and configuration only.
- `equivalent`: an argument and a test.  The machine code differs, or there is no upstream counterpart to compare with.
- `fix`: a deliberate bug fix.  It changes behaviour at its trigger and nowhere else.
- `DIFFERENT`: an observable difference, with its trigger.
- `UB-only`: differs only where upstream is undefined.
- `not established`.

## Patch 1: `crypto/punycode.c` (`osslpatch.py`)

| # | hunk | verdict | evidence |
|---|---|---|---|
| 1 | first `goto end` becomes `break` | equivalent | `cmp_all.sh`, `adv.c labels3`: every order of labels that fill the buffer or fail.  Exhaustive and fuzzed. |
| 2 | second `goto end` becomes `break` | equivalent | As 1.  No exhaustive mode reaches a code point above 0x10FFFF.  The fuzzers and `adv.c labels3` do, and they kill mutant m02. |
| 3 | added `if (result == -1) break;` | equivalent | As 2.  `result` is -1 only on those two paths. |
| 4 | `result != -1 &&` before the final NUL | equivalent | As 1.  Mutant m01 is killed. |
| 5 | no label `end:` | equivalent | As 1. |
| 6 | `memmove` becomes a backward loop of typed element copies | equivalent | `0 <= i <= written_out < max_out` holds there, so both ranges are in the array, and copying from the top down reads each element before it is overwritten.  Exhaustive `dec4` and `decalpha`, fuzzed; `adv.c bigshift` (shifts across 2^16 and 2^24), `alias` (the input inside the output array), `guard` (objects flush against `PROT_NONE` pages).  Mutants m03, m04 are killed. |
| 7 | `quickproof:` comments on the changed lines | identical | Comments.  `ossl_assert` stays on line 267: `osslpatch.py` checks it, and `regress.sh` compares a debug build's message. |

## Patch 1: `patch/units/packet_ext.c` (`extract.py`)

| # | hunk | verdict | evidence |
|---|---|---|---|
| 8 | the ten functions and two macros, on upstream's lines (`#line`) | identical | Against `crypto/packet.c` on the real headers, every function that exists on its own in the objects.  The whole file is what `extract.py` writes. |
| 9 | the rest of `crypto/packet.c` | equivalent | It stays upstream's, outside the unit, and nothing proved calls it.  In the patched library it is upstream's object. |
| 10 | the includes of `crypto/packet.c` left out | identical | As 8. |

## Patch 1: `patch/include/`

| # | hunk | verdict | evidence |
|---|---|---|---|
| 11 | `e_os2.h`: `ossl_inline` | identical | `packet_ext.c` on the shim with upstream's bit-field equals `crypto/packet.c`. |
| 12 | `common.h`: `ossl_likely`, `ossl_unlikely` | identical | As 11.  Under CompCert `__GNUC__` is undefined, so they are plain `(x)`: `__builtin_expect` is in no function of `code.v`. |
| 13 | `common.h`: `ossl_assert` for NDEBUG only, `#error` otherwise | equivalent | C1 uses the same flag.  In a debug build of the real library the patched file gives upstream's message (`regress.sh`). |
| 14 | `common.h`: `HAS_PREFIX`, the includes | identical | As 11, and `extract.py --check` compares the macro with upstream. |
| 15 | `common.h`: `strlen`, `strchr`, `strncmp` private, by static functions and rename macros | equivalent | `shimcmp.c`, signed and unsigned `char`: against glibc, and on all 2^32 strings of 4 octets the prefix test agrees.  Mutants m21, m22, m23 are killed.  Calls do not reach an interposed libc function. |
| 16 | `cryptlib.h`: `OPENSSL_zalloc`, `OPENSSL_free`, `OPENSSL_FILE`, `OPENSSL_LINE`; prototypes without `OSSL_CRYPTO_ALLOC` | identical | As 11.  H's trace has upstream's `crypto/packet.c:110` and `:533`; mutant m33 (a moved `#line`) is killed. |
| 17 | `packet.h`: the structures, except row 18 | identical | As 11.  Sizes and offsets compared by `regress.sh`. |
| 18 | `packet.h`: `endfirst` a plain `unsigned int` | equivalent | The only store here is `= 0`; the only reads test for zero.  Same size (56) and place (octet 48).  Mutant m30 is killed.  This holds because the unit's WPACKET functions are private: upstream's initialisers write one bit of that word and leave the rest as found, so a WPACKET they set up must not reach the unit's copies.  In the patched library it cannot. |
| 19 | `packet.h`: prototypes, `BUF_MEM_grow` | identical | As 11. |

## Patch 1: `patch/shim/ossl_shim.c`

| # | function | verdict | evidence |
|---|---|---|---|
| 20 | `CRYPTO_set_mem_functions`, `CRYPTO_malloc`, `CRYPTO_zalloc`, `CRYPTO_free`: called directly | equivalent | `adv.c mem`: the same calls and results as `crypto/mem.c`, in fresh processes.  H's trace equals upstream's in every fuzzed and exhaustive call, file and line included.  Mutants m26, m27, m40 are killed. |
| 21 | the same, the default allocator, success | equivalent | One allocation of 40 octets, zeroed, then one free, compared call by call.  Mutants m24, m25 are killed. |
| 22 | the failure report | **DIFFERENT** | Known difference 1.  Trigger: the 40-octet allocation fails.  The same result and buffer; the real library also reports.  `core.h` checks that this is the whole difference. |
| 23 | custom allocators in the library | **DIFFERENT** | Known difference 2.  Trigger: upstream's `CRYPTO_set_mem_functions`, then `ossl_a2ulabel`.  The object is private, so the record comes from `malloc`. |
| 24 | `BUF_MEM_grow` | **DIFFERENT** | Known difference 3.  Trigger: the unit's `WPACKET_reserve_bytes` with `pkt->buf != NULL` growing past `max`; not reachable in the patched library.  `adv.c bufmem`: the same result, fields and bytes; with a custom allocator the same calls, file and line included, and WPACKET over a `BUF_MEM` the same bytes.  Mutants m41, m42, m43 are killed. |
| 25 | the knob and counters | **DIFFERENT** | Known difference 4.  Only harnesses write them, and they are private in the library object. |
| 26 | `memcpy`, `memset` of `quickproof/libc/libc.c` | UB-only | Known difference 5.  The same on separate objects, in every comparison above.  Overlapping `in` and `out`: `adv.c aliasa2u` shows calls that differ, where upstream is undefined. |
| 27 | `malloc`, `free` become `quickproof_malloc`, `quickproof_free` | equivalent | The name only. |

## Patch 1: the build

| # | item | verdict | evidence |
|---|---|---|---|
| 28 | `quickproof.conf`: only `-DNDEBUG` | equivalent | Upstream's default.  OpenSSL's other flags change nothing in these files. |
| 29 | exported symbols of the patched library | identical | `regress.sh`: the object exports `ossl_a2ulabel` and `ossl_punycode_decode` alone.  A shared `libcrypto` built from each library has the same defined symbols and the same undefined ones. |
| 30 | signed or unsigned `char` | equivalent | Row 15; `cmp_all.sh` compares `-funsigned-char`. |
| 31 | 32-bit | equivalent | No 32-bit libc here: `m32.sh` runs upstream on the shim against V natively on i386.  U was not run on i386. |
| 32 | CompCert | equivalent | `ccomp.sh`: V and H compiled by ccomp pass `exh.c`'s `fail` and `a2upre` against U and P.  `difftest.sh`: P compiled by ccomp equals P by gcc.  `clightgen` accepts the units and `qp lint` is clean. |
| 33 | `CHARSET_EBCDIC` | not established | Not built.  The edits do not touch characters, and the rest of the C is upstream's, except the string functions of row 15, which compare octets. |

## Patch 2

| # | hunk | verdict | evidence |
|---|---|---|---|
| 34 | D1: `HAS_PREFIX` becomes `HAS_CASE_PREFIX` in `ossl_a2ulabel`, with the macro and `OPENSSL_strncasecmp` private in `common.h` | fix | Trigger: a label starts with `XN--`, `Xn--` or `xN--`.  `core.h` and `fz_nc.c` compare on every input of the default lane: off the trigger the same as U, on it the same as U with the prefix in lowercase.  `e2e.sh`: 8 of 17 rows differ, and all 10 rows with such a prefix equal upstream on the lowercase prefix.  `shimcmp.c`: exactly 4 of the 2^32 strings of 4 octets pass the prefix test.  `ossl_punycode_decode` is the same machine code in C2 and C3 (`cmp_all.sh`).  Mutants m05, m06, m07, m14 are killed. |

## Totals

| verdict | rows |
|---|---|
| fix | 1: row 34 |
| identical | 10 |
| equivalent | 17 |
| DIFFERENT | 4: rows 22 to 25, the known differences 1 to 4 |
| UB-only | 1: row 26, known difference 5 |
| not established | 1: `CHARSET_EBCDIC` (row 33) |

## How to run it

`CLANG=/path/to/clang W=/path/to/workdir patch/equiv/setup.sh`, then `build.sh`, then the scripts in `patch/equiv/`.  Builds and corpora stay
in `W`.  Each script runs the default lane.  `lane.sh SCRIPT` runs it in the C1-against-C2 lane, after `lane.sh build.sh` and
`lane.sh mkpatched.sh notest`.

## Results

From a fresh clone, with an empty work directory, 2026-11-05: gcc 15.2, clang 23.1.4, CompCert 3.15.
Both lanes ran each script below.  The machine was shared with other jobs, so the run counts are not a measure of speed.

**Machine code** (`cmp_all.sh`).  gcc -O3, release, debug and `-funsigned-char`: `ossl_a2ulabel` is identical in C1 and C2, and
`ossl_punycode_decode` differs, by the loop of typed copies.  clang -O3: `ossl_a2ulabel` of C1 and C2 has the same instructions with one
`inc %r14` moved.  C2 against C3: `ossl_punycode_decode` is identical under both compilers, and `ossl_a2ulabel` differs, by D1.  Against the
source clightgen takes, `ossl_a2ulabel` also differs by the private string functions.  `packet_ext.c` is identical to `crypto/packet.c` on the
real headers and on the shim with upstream's bit-field, under both compilers; on the shim as it is, what differs is what `endfirst`'s width
changes.

**Exhaustive** (`run_exh.sh`, gcc -O3, U, P, V, H on each call, whole buffers with guards).  No difference in either lane: 8,272,895,560
`ossl_a2ulabel` calls and 30,561,571,240 `ossl_punycode_decode` calls per lane.

| mode | inputs | calls per lane | prefix not in lowercase | changed by D1, C3 lane | changed by D1, C2 lane |
|---|---|---|---|---|---|
| `a2u3` | every string up to 3 octets; outlen 0..17, 32, 96; NULL | 366,226,432 | 0 | 0 | 0 |
| `a2u4` | every NUL-free string of 4 octets, outlen 96 | 4,228,250,625 | 3 | 3 | 0 |
| `a2upre` | each case of the prefix, then every suffix up to 3 octets; those outlens; NULL | 1,464,905,728 | 1,098,679,296 | 947,143,740 | 0 |
| `a2udot` | 9 symbols with `.`, up to length 9, outlens at the boundaries | 2,179,240,250 | 1,536,150 | 1,471,173 | 0 |
| `fail` | prefixes and suffixes up to 2 octets, the full comparator (allocator trace, error queue), 5 failure masks | 34,272,525 | 20,563,515 | 3,718,800 | 0 |
| `dec4` | every byte string up to 4 octets, bounds 0..5 | 25,870,861,830 | | | |
| `decalpha` | 12 symbols, up to length 8, bounds 0..9 | 4,690,709,410 | | | |

"Changed by D1" counts calls where C3 acts differently from U on the same input.  On each of them C3 equals U on the input with the prefix in
lowercase.  In `a2u4` exactly 3 of the 4,228,250,625 strings change: `XN--`, `Xn--` and `xN--`.  `fail` injected 24,806,780 allocation failures
per lane.  No exhaustive mode reaches a code point above 0x10FFFF: that takes 5 digits or more.

**Fuzzing** (`run_fuzz.sh`, libFuzzer, outlen and bounds drawn at the boundaries of what the input needs, buffers carried over from call to
call, failed allocations).  No difference, no sanitizer report, 0 artifacts in either lane.

| target | build | C3 lane, 40 min | last coverage rise | C2 lane, 30 min | last coverage rise |
|---|---|---|---|---|---|
| `fz_script.c` | clang -O1, ASan + UBSan, instrumented `libcrypto` | 3,222,968 scripts of up to 12 calls | run 763,896 | 3,710,924 | run 3,286,720 |
| `fz_script.c` | clang -O3, no sanitizers, guards | 10,830,981 | run 295,150 | 14,021,265 | run 392,616 |
| `fz_nc.c` | clang -O1, ASan + UBSan | 12,780,028 | run 4,967,818 | 13,942,870 | run 109,879 |

Coverage still rose late in two of these runs, so they had not settled.  In the C3 lane `fz_nc.c` made 12,704,021 calls, 3,964,041 with a prefix
not in lowercase, of which 1,382,330 were changed by D1, with results OK 2,229,259, violation 3,525,042 and other 6,949,720.  The C3 corpora
also pass under gcc -O3 (2095 inputs, `replay.c`).

**Coverage** (`coverage.sh`: the corpora and `adv.c mem`, `bufmem` on a coverage build, P and V counted apart, C3 lane).  Every changed line of
`crypto/punycode.c` is reached in both copies.  In P: the typed copies 8.24M times, the first `break` 535, the second 25, the NUL test 4.45k; in
V: 29.7M, 2.70k, 116, 20.8k.  Not reached in `punycode.c`, neither patched: line 132, the `enc_len >= UINT_MAX` guard, which `adv.c crash`
reaches without coverage, and 178, the overflow test of `w`, reached by no test.  Not reached in `packet_ext.c` (19 lines): the `lenbytes`
branches and the failures of `ossl_assert`, dead here and settled by row 8.  Not reached in `ossl_shim.c`: the knob, which the harnesses
exercise.

**Mutants** (`run_mutants.sh`, `run_mutants_o3.sh`, `mkmutants.py`).  35 mutants of the patches, the extract and the shim, and the positive
control: 36 of 36 killed, in each lane.  The four mutants of the prefix test die in the name-constraint fuzzer too.  Six change data on one
side only, and show that no two builds share a datum.  Thirteen covering every hunk go through the -O3 fuzz target (13 killed) and through the
gcc -O3 exhaustive driver (12 killed, and m02 by `adv.c labels3`), in each lane.

**Adversarial cases** (`adv.c`, each lane).  Every subset of the first 12 allocator calls failing in a fresh thread: U = P in result, buffer,
trace with file and line, error queue (12,288 runs per build, 6144 with a failed allocation).  3-label names at every outlen 0..44, in every
order of a label that fills the buffer, does not decode or decodes above 0x10FFFF (197,730 calls).  Shifts of up to 16,777,217 elements.  Bounds of
`UINT_MAX`.  The input inside the output array, `*pout_length` inside it (28,760,920 calls).  Labels of 505 to 519 and 1024 code points (2496
calls).  NULL `in`, `pDecoded`, `pout_length`: the same fate in all four.  Objects flush against `PROT_NONE` pages at -O3 (2848 calls).  Up to 3000
code points (504 calls).  `crypto/mem.c` against the unit in 6 scenarios in fresh processes.  `BUF_MEM_grow` on 9067 states, allocation failure
included.  Overlapping `in` and `out` in `ossl_a2ulabel`: 2 of 65 calls differ between the framework's `memcpy` and glibc's, where upstream is
undefined.

**String functions** (`shimcmp.c`, signed and unsigned `char`).  No difference in 262,144 `strlen`, 537,133,056 `strchr`, 132,579,328 `strncmp`
and 132,579,328 `strncasecmp` comparisons.  Of the 2^32 strings of 4 octets, exactly 4 match the prefix case-insensitively and 1 case-sensitively.

**i386** (`m32.sh`, each lane).  Upstream on the shim against V: 61,021,205 decode and 488,169,640 a2ulabel calls, no difference.

**CompCert** (`ccomp.sh`, each lane).  V and H compiled by ccomp pass `fail` (34,272,525 calls) and `a2upre` (1,464,905,728 calls) against U and P.

**Upstream's tests.**  `mkpatched.sh`, each lane: on the patched library, `make test` passes: 356 files, 4090 tests, 52 recipes skipped.  `fuzz/corpora`
was in place for punycode and x509, because those recipes otherwise pass by skipping.  In a `--debug` build with each stage's `crypto/punycode.c`, `test_punycode`, `test_eai_data`, `test_v3name`, `test_verify`, `test_x509`,
`test_fuzz_punycode`, `test_fuzz_x509` and `test_fuzz_v3name` pass (8 files, 384 tests).

**The second differential test.**  `difftest.sh 100000 "1 2 3"`, in the C3 tree: R = O and O = I on all three seeds, under gcc -O2; the same under ASan and UBSan; and P
compiled by ccomp equals P by gcc.  P ~ O: of the 300,000 calls, 17,732 have a prefix not in lowercase, each equal to the call with the prefix in
lowercase, and 6,180 of those are changed by D1.  Its builds share the shim's allocator, so it cannot see the allocator or the error queue.

**The real caller.**  `e2e.sh`: `openssl verify`, upstream against the patched library, on 17 constraints and mailboxes.  In the C2 lane no row
differs.  In the C3 lane exactly 8 rows differ, C1 to C6, B1 and B2, and each of the 10 rows with an uppercase prefix equals upstream on the
lowercase prefix.

**The rest of `regress.sh`.**  Each lane: the reproduce check passes, a debug build dies with upstream's message and status on NULL `out` and on
outlen 0, the structures have upstream's sizes and offsets, the object exports only upstream's two symbols, and a shared `libcrypto` built from
each library has the same 5906 defined symbols and the same undefined ones.

**The specs**, run natively (`qp fuzz`, 500 runs each) on C1, C2 and C3.  C1 and C2: the same result and counts for every spec: 16 pass,
`rfc_ace_any_case` fails 265 runs and `x_a2ulabel` 21.  C3: both pass.  On all three `x_decode` reaches the runner's 10-second limit on 22 runs,
with no failed check, and with a limit of 600 seconds it passes all 500.  `qp interp`, 6 runs each: no stuck state in the code of C2 or C3.  On
C2 `rfc_ace_any_case` stops at the null store of `gp_assert`, the spec's own failed check.  One of `x_decode`'s runs timed out on each.  `suite` is the
conjunction of the 19 and has no run of its own.

**Running time.**  Not behaviour, and compared nowhere else.  The loop of typed copies is slower than `memmove`: measured once with a throwaway timer, gcc -O3 on a
shared machine, `ossl_punycode_decode` on inputs of 2133 to 4183 octets takes 28 to 48% longer in C3 than in C1.  C2's function is the same machine code.

**What this does not show.**  U was not run on i386.  `CHARSET_EBCDIC` was not built.  The fuzzers ran V compiled by clang, which is not the
theorems' Clight semantics, `qp interp` ran each spec 6 times only, and the fuzzers had not settled.  Testing finds differences; it cannot show
that none remain.

**Proofs.**  These tests ran before the proof, on the same C3.  The proof of the 19 specs on C3 is in this repository (README.md).
