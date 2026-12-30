/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.RingTheory.TensorProduct.Maps
public import StacksFrontier.RingTheory.Valuation.TranscendentalResidueRatio

import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Detecting a primitive tensor by a coordinate of its specialization -/

@[expose] public section

namespace ValuationSubring

open IsLocalRing TensorProduct

/-- Divide a vector over a valuation ring by a common factor, normalizing
one coordinate to one. The basis may have infinite index set. -/
private theorem primitive_coordinate {R M ι : Type*} [CommRing R] [IsDomain R]
    [ValuationRing R] [AddCommGroup M] [Module R M] (b : Module.Basis ι R M)
    {x : M} (hx : x ≠ 0) :
    ∃ (a : R) (y : M) (i : ι), a ≠ 0 ∧ x = a • y ∧ b.repr y i = 1 := by
  classical
  let c := b.repr x
  have support : c.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun h ↦ hx (b.repr.injective (h.trans (map_zero b.repr).symm)))
  obtain ⟨i, hi, divides⟩ := ValuationRing.exists_dvd_forall_of_finset c.support support c
  have nz := Finsupp.mem_support_iff.mp hi
  have dividesAll (j : ι) : c i ∣ c j := by
    by_cases hj : j ∈ c.support
    · exact divides j hj
    · rw [Finsupp.notMem_support_iff.mp hj]
      exact dvd_zero _
  choose q hq using dividesAll
  let d := Finsupp.onFinset c.support q (fun j hj ↦
    Finsupp.mem_support_iff.mpr ((hq j).trans_ne (mul_ne_zero nz hj)))
  refine ⟨c i, b.repr.symm d, i, nz, ?_, ?_⟩
  · apply b.repr.injective
    rw [map_smul, LinearEquiv.apply_symm_apply]
    exact Finsupp.ext fun j ↦ hq j
  · rw [LinearEquiv.apply_symm_apply]
    change q i = 1
    exact mul_left_cancel₀ nz ((hq i).symm.trans (mul_one _).symm)

/-- Reduction carries the coordinates of a base-changed basis to the
original coordinates. A normalized coordinate therefore survives reduction. -/
theorem tensorProduct_exists_primitive_factor
    (K F K' : Type*) [Field K] [CommRing F] [Nontrivial F] [NoZeroDivisors F]
    [Field K'] [Algebra K F] [Algebra K K']
    (A : ValuationSubring K') (hK : ∀ c : K, algebraMap K K' c ∈ A) (σ : A →+* K)
    (_hker : RingHom.ker σ = maximalIdeal A)
    (hsec : ∀ c : K, σ ⟨algebraMap K K' c, hK c⟩ = c) :
    let : Algebra K A := ((algebraMap K K').codRestrict A.toSubring hK).toAlgebra
    let hσAlg : A →ₐ[K] F :=
      { toRingHom := (algebraMap K F).comp σ
        commutes' := fun c ↦ congrArg (algebraMap K F) (hsec c) }
    let Ψ : TensorProduct K F A →ₐ[K] F :=
      Algebra.TensorProduct.lift (AlgHom.id K F) hσAlg (fun _ _ ↦ mul_comm _ _)
    ∀ z : TensorProduct K F A, z ≠ 0 →
      ∃ a : A, a ≠ 0 ∧ ∃ z' : TensorProduct K F A,
        z = ((1 : F) ⊗ₜ[K] a) * z' ∧ Ψ z' ≠ 0 := by
  intro alg hσAlg Ψ z hz
  let : Algebra A (F ⊗[K] A) := Algebra.TensorProduct.rightAlgebra
  let e := Module.Basis.ofVectorSpace K F
  let b := (e.baseChange A).map (Algebra.TensorProduct.commRight K A F).toLinearEquiv
  obtain ⟨a, y, i, ha, hzy, hi⟩ := primitive_coordinate b hz
  have coordReduction (t : F ⊗[K] A) : e.repr (Ψ t) i = σ (b.repr t i) := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, add_apply, hx, hy]
    | tmul x r =>
        have ht : Ψ (x ⊗ₜ[K] r) = σ r • x := by
          rw [Algebra.smul_def]
          exact mul_comm x (algebraMap K F (σ r))
        rw [ht, map_smul, smul_apply, smul_eq_mul]
        change σ r * e.repr x i = σ ((e.baseChange A).repr (r ⊗ₜ[K] x) i)
        rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, map_mul, mul_comm (σ r)]
        exact congrArg (fun c : K ↦ c * σ r) (hsec (e.repr x i)).symm
  refine ⟨a, ha, y, ?_, ?_⟩
  · exact hzy.trans (Algebra.smul_def a y)
  · intro h
    have hcoord := coordReduction y
    rw [h, map_zero, zero_apply, hi, map_one] at hcoord
    exact zero_ne_one hcoord

end ValuationSubring
