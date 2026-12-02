(* Law rj_a2ulabel_any: its program (the contract's whole_prog), its compspecs and the context of its main
   (harness/rj_a2ulabel_any.c), with the shared specifications of what main calls. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.VSU.
Require Import VST.floyd.library.
Require Import QuickProof.Contract QuickProof.EnvBodies QuickProof.Assembly.
Require OpensslPunycode.proof.shim.ShimSpec.
Require OpensslPunycode.proof.punycode.PunySpec.
Require OpensslPunycode.proof.laws.common.HelperSpec.
Require OpensslPunycode.contracts.rj_a2ulabel_any.
Require Import OpensslPunycode.harness.rj_a2ulabel_any.code.

Definition p := OpensslPunycode.contracts.rj_a2ulabel_any.whole_prog.

(* The law's compspecs: the composites of its program. *)
Definition comps := ltac:(let x := eval vm_compute in (prog_composites p) in exact x).
Definition cprog : Clight.program := Clightdefs.mkprogram comps nil nil 1%positive Logic.I.
#[export] Instance CS : compspecs. make_compspecs cprog. Defined.

(* What main calls, and the allocator's CRYPTO_malloc and CRYPTO_free: their addresses initialise the shim's
   malloc_impl and free_impl, which main's precondition describes only for functions of main's context. *)
Definition Gmain : funspecs :=
  [nondet_size_spec; nondet_u8_spec; gp_assert_spec;
   OpensslPunycode.proof.laws.common.HelperSpec.upto_spec;
   OpensslPunycode.proof.laws.common.HelperSpec.any_bytes_spec;
   OpensslPunycode.proof.laws.common.HelperSpec.copy_of_spec;
   OpensslPunycode.proof.laws.common.HelperSpec.bytes_eq_spec;
   OpensslPunycode.proof.punycode.PunySpec.ossl_a2ulabel_spec;
   OpensslPunycode.proof.shim.ShimSpec.CRYPTO_malloc_spec; OpensslPunycode.proof.shim.ShimSpec.CRYPTO_free_spec].
