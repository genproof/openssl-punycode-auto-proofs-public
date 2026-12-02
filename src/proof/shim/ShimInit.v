(* The shim's state at the start of a run, for the mains of the laws: main's precondition gives the allocator's
   globals as initialised (patch/shim/ossl_shim.c), which is ShimSpec.shim_impl. *)
Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require QuickProof.Assembly.
Require Import OpensslPunycode.proof.shim.ShimSpec.
Require Import OpensslPunycode.shim.code.

Local Open Scope logic.

(* The allocator's state as main's precondition gives it at the start of a run (allow_customize = 1, the two
   function pointers as initialised), under any compspecs: it is shim_impl.  The functions' addresses are
   pointers (headptr: they are globals of the program). *)
Lemma shim_impl_init {cs: compspecs} (gv: globals):
  headptr (gv _CRYPTO_malloc) -> headptr (gv _CRYPTO_free) ->
  @data_at cs Ews tint (Vint (Int.repr 1)) (gv _allow_customize) *
  @data_at cs Ews (tptr t_malloc_fn) (offset_val (Ptrofs.unsigned (Ptrofs.repr 0)) (gv _CRYPTO_malloc))
    (gv _malloc_impl) *
  @data_at cs Ews (tptr t_free_fn) (offset_val (Ptrofs.unsigned (Ptrofs.repr 0)) (gv _CRYPTO_free)) (gv _free_impl)
  |-- shim_impl gv.
Proof.
  intros Hm Hf. unfold shim_impl. Exists (Int.repr 1).
  destruct Hm as [bm Hm]. destruct Hf as [bf Hf]. rewrite Hm, Hf. simpl offset_val.
  rewrite !Ptrofs.add_zero.
  rewrite (@data_at_change_composite cs CS (QuickProof.Assembly.CCE_any cs CS) Ews tint _ _ (JMeq_refl _))
    by reflexivity.
  rewrite (@data_at_change_composite cs CS (QuickProof.Assembly.CCE_any cs CS) Ews (tptr t_malloc_fn) _ _
    (JMeq_refl _)) by reflexivity.
  rewrite (@data_at_change_composite cs CS (QuickProof.Assembly.CCE_any cs CS) Ews (tptr t_free_fn) _ _
    (JMeq_refl _)) by reflexivity.
  cancel.
Qed.
