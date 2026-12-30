/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Basic

/-!
# Clearing denominators of invariant elements

An element algebraic over a fraction field can be multiplied by a
nonzero denominator to make it integral. The multiplier is invariant
under the action and does not change the field generated after a
further extension of the ground field.
-/

@[expose] public section

namespace HilbertianFields.Haran

open IntermediateField Polynomial

/-- Clear denominators while preserving invariance and the simple
extension of any larger ground field in the ambient field. -/
theorem exists_integral_invariant_multiple (R : Type*) [CommRing R] [IsDomain R]
    {A B E G : Type*} [Field A] [Field B] [Field E] [Group G] [Algebra R A]
    [IsFractionRing R A] [Algebra R E] [Algebra A E] [IsScalarTower R A E] [Algebra B E]
    (ρ : G →* Gal(E/A))
    (hB : Set.range (algebraMap A E) ⊆ Set.range (algebraMap B E))
    {y : E} (hy : IsIntegral A y) (hfix : ∀ g, ρ g y = y) :
    ∃ z : E, (∀ g, ρ g z = z) ∧ (∃ p : R[X], p.Monic ∧ Irreducible p ∧ aeval z p = 0) ∧
      B⟮z⟯ = B⟮y⟯ := by
  obtain ⟨c, hc⟩ := hy.exists_multiple_integral_of_isLocalization (nonZeroDivisors R) y
  have hn : algebraMap R A c.val ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective R A)).mpr (nonZeroDivisors.ne_zero c.property)
  obtain ⟨b, hb⟩ := hB ⟨algebraMap R A c.val, rfl⟩
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, map_zero] at hb
    exact hn ((map_eq_zero_iff _ (algebraMap A E).injective).mp hb.symm)
  refine ⟨c • y, fun g ↦ ?_, ⟨_, minpoly.monic hc, minpoly.irreducible hc, minpoly.aeval R _⟩,
    ?_⟩
  · change ρ g (c.val • y) = c.val • y
    rw [← IsScalarTower.algebraMap_smul A c.val y, map_smul, hfix]
  · change B⟮c.val • y⟯ = B⟮y⟯
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R A E, ← hb, mul_comm,
      adjoin_simple_mul_algebraMap y b hb0]

end HilbertianFields.Haran
