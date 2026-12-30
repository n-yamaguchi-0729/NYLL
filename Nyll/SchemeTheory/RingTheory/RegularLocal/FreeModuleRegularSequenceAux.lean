/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.QuotSMulTop
public import Nyll.SchemeTheory.RingTheory.RegularLocal.FreeModuleRegularScalar
public import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Weak regularity on a nontrivial free module

Weak regularity of a sequence on a nontrivial free module is equivalent to weak
regularity on the ring. Compare each quotient preceding a term of the sequence by tensoring with the
faithfully flat free module.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
namespace RingTheory_Sequence_isWeaklyRegular_of_free_aux

open scoped Pointwise TensorProduct

theorem _root_.RingTheory.Sequence.isWeaklyRegular_of_free_aux.{u, v}
    {R : Type u} {M : Type max u v} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Nontrivial M] {s : List R} :
    RingTheory.Sequence.IsWeaklyRegular M s ↔ RingTheory.Sequence.IsWeaklyRegular R s := by
  rw [RingTheory.Sequence.isWeaklyRegular_iff_fin, RingTheory.Sequence.isWeaklyRegular_iff_fin]
  refine forall_congr' fun i => ?_
  let I := Ideal.ofList (s.take i)
  have hI : I • (⊤ : Submodule R R) = I := by rw [Ideal.smul_eq_mul, Ideal.mul_top]
  change IsSMulRegular (M ⧸ (I • ⊤ : Submodule R M)) s[i] ↔
    IsSMulRegular (R ⧸ (I • ⊤ : Submodule R R)) s[i]
  rw [← (TensorProduct.tensorQuotEquivQuotSMul M I).isSMulRegular_congr s[i], hI]
  have hmap : (LinearMap.lsmul R (R ⧸ I) s[i]).lTensor M =
      LinearMap.lsmul R (M ⊗[R] (R ⧸ I)) s[i] :=
    TensorProduct.ext' fun _ _ => by
      simp only [LinearMap.lTensor_tmul, LinearMap.lsmul_apply, TensorProduct.tmul_smul]
  change Function.Injective (LinearMap.lsmul R (M ⊗[R] (R ⧸ I)) s[i]) ↔
    Function.Injective (LinearMap.lsmul R (R ⧸ I) s[i])
  rw [← hmap]
  exact Module.FaithfullyFlat.lTensor_injective_iff_injective R M _
end RingTheory_Sequence_isWeaklyRegular_of_free_aux
end AlgebraicCurves.Foundations.CommutativeAlgebra.Proofs
end ProofImplementation
