(* The program of law rfc_ace_any_case (harness/rfc_ace_any_case.c), its compspecs and the context of its main: the
   helpers of harness/laws_common.h it calls (src/proof/laws/common/HelperSpec.v), ossl_a2ulabel
   (src/proof/punycode/PunySpec.v) and the environment. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.VSU.
Require Import VST.floyd.library.
Require Import QuickProof.Contract QuickProof.EnvBodies QuickProof.Assembly.
Require OpensslPunycode.proof.shim.ShimSpec.
Require OpensslPunycode.proof.punycode.PunySpec.
Require OpensslPunycode.proof.laws.common.HelperSpec.
Require OpensslPunycode.contracts.rfc_ace_any_case.

(* The law's program: the contract's whole_prog. *)
Definition p := OpensslPunycode.contracts.rfc_ace_any_case.whole_prog.

(* The law's compspecs: the composites of its program. *)
Definition comps := ltac:(let x := eval vm_compute in (prog_composites p) in exact x).
Definition cprog : Clight.program := Clightdefs.mkprogram comps nil nil 1%positive Logic.I.
#[export] Instance CS : compspecs. make_compspecs cprog. Defined.

Module H := OpensslPunycode.proof.laws.common.HelperSpec.

(* What main calls, and the allocator's CRYPTO_malloc and CRYPTO_free: their addresses initialise the shim's
   malloc_impl and free_impl, which main's precondition describes only for functions of main's context. *)
Definition Gmain : funspecs :=
  [H.upto_spec; H.any_bytes_spec; nondet_size_spec; H.copy_of_spec; nondet_u8_spec;
   OpensslPunycode.proof.punycode.PunySpec.ossl_a2ulabel_spec; H.bytes_eq_spec; gp_assert_spec;
   OpensslPunycode.proof.shim.ShimSpec.CRYPTO_malloc_spec; OpensslPunycode.proof.shim.ShimSpec.CRYPTO_free_spec].
