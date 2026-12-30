/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Taylor.Taylor
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.Taylor.IsConfluentPatternEqLtJetMult
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Jets on a linear system

Extend the linear jet evaluation from the section space to the function field.
Its kernel on the given span is intrinsic. The confluent-pattern theorem
identifies this kernel with the sections vanishing along the jet divisor.
-/

public section

namespace AlgebraicCurve

theorem isUnit_det_jetMatrix_iff_span_inf_riemannRochSpace_eq_bot
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (A : Divisor K F) {M : ℕ} (f : Fin M → F) (hf : LinearIndependent K f)
    (hfA : ∀ j, f j ∈ riemannRochSpace A)
    (P : Fin M → Place K F) (t : Fin M → F) (e : Fin M → ℕ)
    (hP : IsConfluentPattern P t e) (hrat : ∀ i, (P i).IsRational)
    (ht : ∀ i, (P i).ord (t i) = 1) (hA : ∀ i, A (P i) = 0) :
    IsUnit (jetMatrix P t e f).det ↔
      Submodule.span K (Set.range f) ⊓ riemannRochSpace (A - jetDivisor P) = ⊥ := by
  classical
  let V := riemannRochSpace A
  have regular (x : V) (i) : x.val ∈ (P i).toValuationSubring := by
    have h := mem_riemannRochSpace_iff.mp x.property (P i)
    rw [hA, neg_zero] at h
    exact (P i).integral_iff_order.mpr
      (h.elim (fun eq => by rw [eq, Place.ord_zero]) id)
  let J : V →ₗ[K] (Fin M → K) := LinearMap.pi fun i =>
    { toFun := fun x => (P i).taylorCoeff (t i) (e i) x.val
      map_add' := fun x y =>
        (P i).taylorCoeff_add (hrat i) (ht i) (regular x i) (regular y i) _
      map_smul' := fun c x =>
        (P i).taylorCoeff_smul (hrat i) (ht i) (regular x i) c _ }
  obtain ⟨u, extension⟩ := LinearMap.exists_extend J
  have entry {x : F} (hx : x ∈ V) (i) :
      u x i = (P i).taylorCoeff (t i) (e i) x :=
    congrFun (LinearMap.congr_fun extension ⟨x, hx⟩) i
  have columns : (jetMatrix P t e f).col = u ∘ f := by
    funext j i
    exact (entry (hfA j) i).symm
  let W := Submodule.span K (Set.range f)
  have le : W ≤ V := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact hfA j
  have cut : W ⊓ LinearMap.ker u = W ⊓ riemannRochSpace (A - jetDivisor P) := by
    ext x
    rw [Submodule.mem_inf, Submodule.mem_inf, LinearMap.mem_ker]
    refine and_congr_right fun hx => ?_
    rcases eq_or_ne x 0 with rfl | nz
    · exact iff_of_true (map_zero _) (Submodule.zero_mem _)
    have row (i) := (P i).forall_lt_taylorCoeff_eq_zero_iff_le_ord
      (hrat i) (ht i) (regular ⟨x, le hx⟩ i) nz (jetMult P (P i))
    constructor
    · intro vanish
      apply mem_riemannRochSpace_iff.mpr
      intro w
      rw [sub_apply, jetDivisor_apply]
      by_cases occurs : w ∈ Set.range P
      · obtain ⟨i, rfl⟩ := occurs
        rw [hA, zero_sub, neg_neg]
        refine Or.inr ((row i).mp ?_)
        intro q hq
        obtain ⟨j, same, exponent⟩ := hP.exists_eq_of_lt_jetMult i hq
        have hj := congrFun vanish j
        rw [entry (le hx), same, hP.1 j i same, exponent] at hj
        exact hj
      · have empty : jetMult P w = 0 := by
          unfold jetMult
          rw [Finset.filter_eq_empty_iff.mpr (fun i _ eq => occurs ⟨i, eq⟩), Finset.card_empty]
        rw [empty, Nat.cast_zero, sub_zero]
        exact mem_riemannRochSpace_iff.mp (le hx) w
    · intro smaller
      funext i
      rw [entry (le hx)]
      have order := (mem_riemannRochSpace_iff.mp smaller (P i)).resolve_left nz
      rw [sub_apply, hA, zero_sub, neg_neg, jetDivisor_apply] at order
      exact (row i).mpr order _ (hP.2.2 i)
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_col_iff_isUnit, columns,
    ← cut, ← disjoint_iff]
  exact ⟨Submodule.range_ker_disjoint, fun h => hf.map h⟩

end AlgebraicCurve
