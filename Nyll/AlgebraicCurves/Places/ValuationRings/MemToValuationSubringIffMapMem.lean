/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module
import Nyll.ValuedFieldTheory.Valuation.ComapResidueCharacteristic

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional

/-!
# Place mem to Valuation Subring iff map mem of forall place eq of test Family
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Place_mem_toValuationSubring_iff_map_mem_of_forall_place_eq_of_testFamily

open AlgebraicCurve

namespace GReadAux

theorem mem_nonunits_iff_mem_and {L : Type*} [Field L] (B : ValuationSubring L) (y : L) :
    y ∈ B.nonunits ↔ y ∈ B ∧ (y = 0 ∨ y⁻¹ ∉ B) := by
  exact ⟨fun h => ⟨B.nonunits_subset h, B.mem_nonunits_iff_or.mp h⟩,
    fun h => B.mem_nonunits_iff_or.mpr h.2⟩

end GReadAux

theorem
  _root_.AlgebraicCurve.Place.mem_toValuationSubring_iff_map_mem_of_forall_place_eq_of_testFamily
    {K F E : Type*} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]
    (x : F) [FiniteDimensional ↥(IntermediateField.adjoin K ({x} : Set F)) F]
    (φ : F →ₐ[K] E) (s : AlgebraicCurve.Place K F) (w : AlgebraicCurve.Place K E)
    (T : Set F)
    (hT : ∀ t ∈ T, φ t ∈ w.toValuationSubring)
    (hvan : ∀ t ∈ T, ∀ c : K, t - algebraMap K F c ∈ s.toValuationSubring.nonunits →
      φ t - algebraMap K E c ∈ w.toValuationSubring.nonunits)
    (hO : ∃ t ∈ T, ∃ c : K, t - algebraMap K F c ∈ s.toValuationSubring.nonunits ∧ t ≠ algebraMap K
      F c)
    (hsep : ∀ s' : AlgebraicCurve.Place K F, (∀ t ∈ T, t ∈ s'.toValuationSubring) →
      (∀ t ∈ T, ∀ c : K, t - algebraMap K F c ∈ s.toValuationSubring.nonunits →
        t - algebraMap K F c ∈ s'.toValuationSubring.nonunits) → s' = s)
    (g : F) :
    g ∈ s.toValuationSubring ↔ φ g ∈ w.toValuationSubring := by
  have outside : ∃ z : F, φ.toRingHom z ∉ w.toValuationSubring := by
    obtain ⟨t, ht, c, hc, ne⟩ := hO
    let z := t - algebraMap K F c
    have nz : φ z ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr (sub_ne_zero.mpr ne)
    have van : φ z ∈ w.toValuationSubring.nonunits := by
      rw [show φ z = φ t - algebraMap K E c by unfold z; rw [map_sub, φ.commutes]]
      exact hvan t ht c hc
    refine ⟨z⁻¹, ?_⟩
    change φ z⁻¹ ∉ w.toValuationSubring
    rw [map_inv₀]
    exact (w.toValuationSubring.mem_nonunits_iff_or.mp van).resolve_left nz
  obtain ⟨u, hu⟩ := Place.exists_toValuationSubring_eq_comap_ringHom_of_finiteDimensional x
    φ.toRingHom w.toValuationSubring (fun a => by
      change φ (algebraMap K F a) ∈ w.toValuationSubring
      rw [φ.commutes]
      exact w.algebraMap_mem' a) outside
  have same : u = s := by
    apply hsep
    · intro t ht
      rw [hu]
      exact hT t ht
    · intro t ht c hc
      rw [hu, ValuationSubring.mem_nonunits_comap_iff]
      change φ (t - algebraMap K F c) ∈ w.toValuationSubring.nonunits
      rw [map_sub, φ.commutes]
      exact hvan t ht c hc
  exact SetLike.ext_iff.mp (same ▸ hu : s.toValuationSubring =
    w.toValuationSubring.comap φ.toRingHom) g

end Place_mem_toValuationSubring_iff_map_mem_of_forall_place_eq_of_testFamily
end AlgebraicCurves.Places.Proofs
end ProofImplementation
