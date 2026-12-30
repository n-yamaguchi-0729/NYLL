/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Regular.SMul
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.Tactic.Ext
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Regular scalar multiplication on a nontrivial free module

Scalar multiplication by a ring element is injective on a nontrivial free module exactly
when multiplication by that element is injective on the ring.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.Algebra.Proofs.isSMulRegular_iff_of_free

open scoped TensorProduct in
theorem _root_.isSMulRegular_iff_of_free {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Free R M] [Nontrivial M] {r : R} :
    IsSMulRegular M r ↔ IsSMulRegular R r := by
  have hmap : (LinearMap.lsmul R R r).lTensor M = LinearMap.lsmul R (M ⊗[R] R) r := by
    exact TensorProduct.ext' fun _ _ => by
      simp only [LinearMap.lTensor_tmul, LinearMap.lsmul_apply, TensorProduct.tmul_smul]
  rw [← (TensorProduct.rid R M).isSMulRegular_congr r]
  change Function.Injective (LinearMap.lsmul R (M ⊗[R] R) r) ↔
    Function.Injective (LinearMap.lsmul R R r)
  rw [← hmap]
  exact Module.FaithfullyFlat.lTensor_injective_iff_injective R M _
end AlgebraicCurves.Foundations.Algebra.Proofs.isSMulRegular_iff_of_free
end ProofImplementation
