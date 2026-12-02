(* The specifications of the shim unit (patch/shim/ossl_shim.c): the allocator of crypto/mem.c (CRYPTO_malloc,
   and CRYPTO_zalloc / CRYPTO_free with the knob and the counters), and BUF_MEM_grow (precondition False:
   WPACKET_reserve_bytes calls it only for a growable WPACKET, which no law creates).  CRYPTO_set_mem_functions is
   called by no law, so the allocator's function pointers keep their initial values: shim_impl carries that.
   buf_realloc and sec_alloc_realloc are reached only from BUF_MEM_grow.
   Under the unit's compspecs (OpensslPunycode.units.Shim.CS). *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import QuickProof.Env.
Require Import OpensslPunycode.proof.common.Bytes.
Require OpensslPunycode.proof.libc.LibcSpec.
Require OpensslPunycode.units.Shim.
Require Import OpensslPunycode.shim.code.

#[export] Instance CS : compspecs := OpensslPunycode.units.Shim.CS.
Definition Vprog : varspecs. mk_varspecs OpensslPunycode.shim.code.prog. Defined.
Local Open Scope logic.

(* ---------------------------------------------------------------------- *)
(* The knob and the counters                                              *)
(* ---------------------------------------------------------------------- *)

(* The types of the allocator's function pointers (CRYPTO_malloc_fn, CRYPTO_free_fn). *)
Definition t_malloc_fn : type := Tfunction (tulong :: tptr tschar :: tint :: nil) (tptr tvoid) cc_default.
Definition t_free_fn : type := Tfunction (tptr tvoid :: tptr tschar :: tint :: nil) tvoid cc_default.

(* The allocator's state of crypto/mem.c on every run of a law: malloc_impl and free_impl are still CRYPTO_malloc
   and CRYPTO_free (no law calls CRYPTO_set_mem_functions), allow_customize is any value (1 at the start, 0 after
   the first allocation).  realloc_impl is read only by BUF_MEM_grow, which no law reaches. *)
Definition shim_impl (gv: globals) : mpred :=
  EX a: int,
  data_at Ews tint (Vint a) (gv _allow_customize) *
  data_at Ews (tptr t_malloc_fn) (gv _CRYPTO_malloc) (gv _malloc_impl) *
  data_at Ews (tptr t_free_fn) (gv _CRYPTO_free) (gv _free_impl).

(* ossl_shim_fail_next = fn, ossl_shim_zalloc_failed = zf, ossl_shim_live = live, and the allocator's state. *)
Definition shim_state (gv: globals) (fn zf live: Z) : mpred :=
  data_at Ews tint (Vint (Int.repr fn)) (gv _ossl_shim_fail_next) *
  data_at Ews tint (Vint (Int.repr zf)) (gv _ossl_shim_zalloc_failed) *
  data_at Ews tlong (Vlong (Int64.repr live)) (gv _ossl_shim_live) *
  shim_impl gv.

Definition shim_bounds (fn zf live: Z) : Prop :=
  Int.min_signed <= fn <= Int.max_signed /\ Int.min_signed <= zf <= Int.max_signed /\
  Int64.min_signed < live < Int64.max_signed.

(* A block of CRYPTO_zalloc: n zero octets (and the token free needs). *)
Definition zblock (n: Z) (p: val) : mpred :=
  malloc_token Ews (tarray tuchar n) p * data_at Ews (tarray tuchar n) (Zrepeat (Vint Int.zero) n) p.

(* The validity of a pointer to a zero-size buffer, from its malloc(0) block's token (sizeof tk <= 0: VST's
   malloc_token_valid_pointer); nothing when the buffer is not empty (then its data_at gives it). *)
Definition zero_tok (cap: Z) (tk: type) (p: val) : mpred :=
  if Z.eq_dec cap 0 then malloc_token Ews tk p else emp.

(* CRYPTO_malloc(num): NULL for num = 0, else malloc's block of num octets, or NULL. *)
Definition CRYPTO_malloc_spec :=
  DECLARE _CRYPTO_malloc
  WITH gv: globals, num: Z, file: val, line: Z
  PRE [ tulong, tptr tschar, tint ]
    PROP (0 <= num <= Ptrofs.max_unsigned; Int.min_signed <= line <= Int.max_signed)
    PARAMS (Vlong (Int64.repr num); file; Vint (Int.repr line)) GLOBALS (gv)
    SEP (shim_impl gv; mem_mgr gv)
  POST [ tptr tvoid ]
    EX p: val,
    PROP (num = 0 -> p = nullval)
    RETURN (p)
    SEP (shim_impl gv; mem_mgr gv;
         if eq_dec p nullval then emp else malloc_token Ews (tarray tuchar num) p * data_at_ Ews (tarray tuchar num) p).

(* What CRYPTO_zalloc(num) does to (p, fn, zf, live): num = 0 gives NULL (sets the failure flag, clears the knob);
   else the knob makes it fail once; else malloc may fail; a block returned counts as live. *)
Definition zalloc_outcome (num fn zf live: Z) (p: val) (fn' zf' live': Z) : Prop :=
  if Z.eq_dec num 0 then p = nullval /\ fn' = 0 /\ zf' = 1 /\ live' = live
  else if Z.eq_dec fn 0 then
    fn' = 0 /\ ((p = nullval /\ zf' = 1 /\ live' = live) \/ (p <> nullval /\ zf' = zf /\ live' = live + 1))
  else p = nullval /\ fn' = 0 /\ zf' = 1 /\ live' = live.

Definition CRYPTO_zalloc_spec :=
  DECLARE _CRYPTO_zalloc
  WITH gv: globals, num: Z, file: val, line: Z, fn: Z, zf: Z, live: Z
  PRE [ tulong, tptr tschar, tint ]
    PROP (0 <= num <= Ptrofs.max_unsigned; Int.min_signed <= line <= Int.max_signed; shim_bounds fn zf live)
    PARAMS (Vlong (Int64.repr num); file; Vint (Int.repr line)) GLOBALS (gv)
    SEP (shim_state gv fn zf live; mem_mgr gv)
  POST [ tptr tvoid ]
    EX p: val, EX fn': Z, EX zf': Z, EX live': Z,
    PROP (zalloc_outcome num fn zf live p fn' zf' live')
    RETURN (p)
    SEP (shim_state gv fn' zf' live'; mem_mgr gv; if eq_dec p nullval then emp else zblock num p).

(* CRYPTO_free(p): a block of n octets (any contents) is released; free(NULL) is nothing. *)
Definition CRYPTO_free_spec :=
  DECLARE _CRYPTO_free
  WITH gv: globals, p: val, n: Z, file: val, line: Z, fn: Z, zf: Z, live: Z
  PRE [ tptr tvoid, tptr tschar, tint ]
    PROP (0 <= n <= Ptrofs.max_unsigned; Int.min_signed <= line <= Int.max_signed; shim_bounds fn zf live)
    PARAMS (p; file; Vint (Int.repr line)) GLOBALS (gv)
    SEP (shim_state gv fn zf live; mem_mgr gv;
         if eq_dec p nullval then emp else malloc_token Ews (tarray tuchar n) p * data_at_ Ews (tarray tuchar n) p)
  POST [ tvoid ]
    PROP () RETURN ()
    SEP (shim_state gv fn zf (if eq_dec p nullval then live else live - 1); mem_mgr gv).

(* The trap: never called (a static WPACKET has no BUF_MEM). *)
Definition BUF_MEM_grow_spec :=
  DECLARE _BUF_MEM_grow
  WITH str: val, len: Z
  PRE [ tptr (Tstruct _buf_mem_st noattr), tulong ]
    PROP (False) PARAMS (str; Vlong (Int64.repr len)) SEP ()
  POST [ tulong ]
    PROP () RETURN (Vlong Int64.zero) SEP ().

(* The callees of each body.  CRYPTO_malloc and CRYPTO_free compare malloc_impl / free_impl with their own address,
   which needs their own specification (a function pointer is a valid pointer); shim_impl names both functions, so
   both are in the context of every body that opens it. *)
Definition Gprog_malloc : funspecs :=
  [CRYPTO_malloc_spec; CRYPTO_free_spec; (_quickproof_malloc, @malloc_spec' CS)].
Definition Gprog_zalloc : funspecs := [CRYPTO_malloc_spec; OpensslPunycode.proof.libc.LibcSpec.memset_spec].
Definition Gprog_free : funspecs :=
  [CRYPTO_malloc_spec; CRYPTO_free_spec; (_quickproof_free, @free_spec' CS)].
Definition Gprog_none : funspecs := [].
