/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Imperfect.GermPowers
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Projection
public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.Algebra.CharP.IntermediateField
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-!
# Changing parameters of a Hilbert point in positive characteristic

Frobenius powers preserve Hilbert points because the original tuple
generates a purely inseparable extension over the transformed tuple.
A shear followed by projection preserves them in every characteristic.
-/

@[expose] public section

namespace HilbertianFields

open MvPolynomial IntermediateField Imperfect

variable {K E ι : Type*} [Field K] [Field E] [Algebra K E]

/-- Taking an exponential-characteristic power of every coordinate
preserves Hilbert points. -/
theorem IsHilbertPoint.frobenius {x : ι → E} (hx : IsHilbertPoint K x)
    (p : ℕ) [ExpChar K p] : IsHilbertPoint K (x ^ p) := by
  refine ⟨algebraicIndependent_iff.mpr ?_, ?_⟩
  · intro P hP
    rw [← aeval_expand] at hP
    exact (expand_eq_zero (expChar_pos K p)).mp (algebraicIndependent_iff.mp hx.independent _ hP)
  let A := adjoin K (Set.range (x ^ p))
  let B := adjoin K (Set.range x)
  have hAB : A ≤ B := by
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact pow_mem (subset_adjoin K _ (Set.mem_range_self i)) p
  have hB : B ≤ (perfectClosure A E).restrictScalars K := by
    refine adjoin_le_iff.mpr ?_
    rintro _ ⟨i, rfl⟩
    refine (mem_perfectClosure_iff_pow_mem p).mpr ⟨1, ?_⟩
    rw [pow_one]
    exact ⟨⟨(x ^ p) i, subset_adjoin K _ (Set.mem_range_self i)⟩, rfl⟩
  let : Algebra A B := (inclusion hAB).toAlgebra
  have : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  intro z hz
  have hm : z ∈ separableClosure A E ⊓ perfectClosure A E :=
    ⟨mem_separableClosure_iff.mpr hz, hB (hx.mem z (hz.tower_top B))⟩
  rw [separableClosure_inf_perfectClosure, mem_bot] at hm
  obtain ⟨a, rfl⟩ := hm
  exact a.property

private theorem independent_linearValue {x : ι ⊕ ι → E} (hx : AlgebraicIndependent K x)
    (b : K) : AlgebraicIndependent K (Sum.elim (x ∘ Sum.inr) (linearValue x b)) := by
  let f : ι ⊕ ι → MvPolynomial (ι ⊕ ι) K := Sum.elim (X ∘ Sum.inr)
    (fun i ↦ X (Sum.inl i) + C b * X (Sum.inr i))
  let g : ι ⊕ ι → MvPolynomial (ι ⊕ ι) K := Sum.elim
    (fun i ↦ X (Sum.inr i) - C b * X (Sum.inl i)) (X ∘ Sum.inl)
  have hf : (fun i ↦ aeval x (f i)) = Sum.elim (x ∘ Sum.inr) (linearValue x b) := by
    funext i
    cases i <;> simp only [f, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, map_add, map_mul,
      aeval_X, aeval_C, linearValue]
  have hg : (fun i ↦ aeval g (f i)) = X := by
    funext i
    cases i <;> simp only [g, f, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, map_add,
      map_mul, aeval_X, aeval_C, algebraMap_eq, sub_add_cancel]
  apply algebraicIndependent_iff.mpr
  intro P hp
  rw [← hf, ← comp_aeval_apply] at hp
  have h := congrArg (aeval g) (algebraicIndependent_iff.mp hx _ hp)
  rwa [comp_aeval_apply, hg, aeval_X_left, AlgHom.id_apply, map_zero] at h

/-- Componentwise linear combinations of two disjoint blocks of a
Hilbert point form a Hilbert point. -/
theorem IsHilbertPoint.linearValue {x : ι ⊕ ι → E} (hx : IsHilbertPoint K x)
    (b : K) : IsHilbertPoint K (Imperfect.linearValue x b) := by
  let y := Sum.elim (x ∘ Sum.inr) (Imperfect.linearValue x b)
  have he : adjoin K (Set.range y) = adjoin K (Set.range x) := by
    refine le_antisymm (adjoin_le_iff.mpr ?_) (adjoin_le_iff.mpr ?_)
    · let B := adjoin K (Set.range x)
      have h (i) : x i ∈ B := subset_adjoin K _ (Set.mem_range_self i)
      rintro _ ⟨i, rfl⟩
      cases i with
      | inl i => exact h (Sum.inr i)
      | inr i => exact B.add_mem (h _) (B.mul_mem (B.algebraMap_mem _) (h _))
    · let A := adjoin K (Set.range y)
      have h (i) : y i ∈ A := subset_adjoin K _ (Set.mem_range_self i)
      rintro _ ⟨i, rfl⟩
      cases i with
      | inr i => exact h (Sum.inl i)
      | inl i =>
        have hm := A.sub_mem (h (Sum.inr i)) (A.mul_mem (A.algebraMap_mem b) (h (Sum.inl i)))
        simp only [y, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
          Imperfect.linearValue, add_sub_cancel_right] at hm
        exact hm
  have hy : IsHilbertPoint K y :=
    ⟨independent_linearValue hx.independent b, by rw [he]; exact hx.mem⟩
  exact hy.comp Sum.inr Sum.inr_injective

end HilbertianFields
