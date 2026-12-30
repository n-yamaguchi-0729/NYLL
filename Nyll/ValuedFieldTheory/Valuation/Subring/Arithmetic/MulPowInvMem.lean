/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Valuation.LocalSubring

/-! # Clearing powers in valuation rings containing the inverse coordinate -/

@[expose] public section

namespace ValuationSubring

theorem exists_mul_pow_inv_mem_of_finiteDimensional_adjoin
    {L : Type*} [Field L] {F : Type*} [Field F] [Algebra L F]
    (f : F) [FiniteDimensional (IntermediateField.adjoin L ({f} : Set F)) F]
    (u : F)
    (h₁ : ∀ V : ValuationSubring F, (∀ a : L, algebraMap L F a ∈ V) → f ∈ V → u ∈ V) :
    ∃ m : ℕ, ∀ V : ValuationSubring F, (∀ a : L, algebraMap L F a ∈ V) → f ∉ V →
      u * (f ^ m)⁻¹ ∈ V := by
  by_cases hf : f = 0
  · refine ⟨0, fun V _ h => ?_⟩
    have hz : f ∈ V := hf.symm ▸ V.zero_mem
    exact (h hz).elim
  let generators : Set F := Set.range (algebraMap L F) ∪ {f}
  let C := Subring.closure generators
  have hu : IsIntegral C u := by
    change u ∈ (integralClosure (Subring.closure generators) F).toSubring
    rw [← iInf_valuationSubring_superset (s := generators), Subring.mem_iInf]
    rintro ⟨V, hV⟩
    exact h₁ V (fun a => hV (Or.inl ⟨a, rfl⟩)) (hV (Or.inr rfl))
  let inverseGenerators : Set F := Set.range (algebraMap L F) ∪ {f⁻¹}
  let R := Subring.closure inverseGenerators
  let r : R := ⟨f⁻¹, Subring.subset_closure (Or.inr rfl)⟩
  let S := Localization.Away r
  have hr : IsUnit (R.subtype r) := isUnit_iff_ne_zero.mpr (inv_ne_zero hf)
  let j : S →+* F := IsLocalization.Away.lift r hr
  have hj (a : R) : j (algebraMap R S a) = (a : F) := IsLocalization.Away.lift_eq r hr a
  have hjinj : Function.Injective j := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers r) j).mpr
    intro a b
    refine ⟨congrArg j, fun h => ?_⟩
    rw [hj a, hj b] at h
    exact congrArg (algebraMap R S) (Subtype.ext h)
  have hbase (a : L) : algebraMap L F a ∈ j.range := by
    let b : R := ⟨algebraMap L F a, Subring.subset_closure (Or.inl ⟨a, rfl⟩)⟩
    exact ⟨algebraMap R S b, hj b⟩
  have hfS : f ∈ j.range := by
    refine ⟨IsLocalization.Away.invSelf (S := S) r, ?_⟩
    have h := congrArg j (IsLocalization.Away.mul_invSelf (S := S) r)
    rw [map_mul, hj r, map_one] at h
    exact ((inv_mul_eq_one₀ hf).mp h).symm
  have hC : C ≤ j.range := by
    apply Subring.closure_le.mpr
    refine Set.union_subset ?_ (Set.singleton_subset_iff.mpr hfS)
    rintro _ ⟨a, rfl⟩
    exact hbase a
  let e : S ≃+* j.range := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun a b h => hjinj (congrArg Subtype.val h), RingHom.rangeRestrict_surjective j⟩
  let : Algebra S F := j.toAlgebra
  let : IsScalarTower R S F := IsScalarTower.of_algebraMap_eq fun a => (hj a).symm
  let toLocalization : C →+* S := e.symm.toRingHom.comp (Subring.inclusion hC)
  have hcomp : (algebraMap S F).comp toLocalization = (RingHom.id F).comp (algebraMap C F) :=
    RingHom.ext fun a =>
      show j (e.symm (Subring.inclusion hC a)) = (a : F) from
        congrArg Subtype.val (e.apply_symm_apply (Subring.inclusion hC a))
  have huS : IsIntegral S u := IsIntegral.map_of_comp_eq toLocalization (RingHom.id F) hcomp hu
  obtain ⟨d, hd⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (Rₘ := S) (Submonoid.powers r) u huS
  obtain ⟨m, hm⟩ := (Submonoid.mem_powers_iff d.val r).mp d.property
  have hscaled : u *
    (f ^ m)⁻¹ ∈ (integralClosure (Subring.closure inverseGenerators) F).toSubring := by
    have h : IsIntegral R (algebraMap R F d.val * u) := by
      simpa only [Submonoid.smul_def, Algebra.smul_def] using hd
    rw [← hm, map_pow, show algebraMap R F r = f⁻¹ from rfl, inv_pow, mul_comm] at h
    exact h
  refine ⟨m, fun V hL hfV => ?_⟩
  rw [← iInf_valuationSubring_superset (s := inverseGenerators), Subring.mem_iInf] at hscaled
  refine hscaled ⟨V, Set.union_subset ?_
    (Set.singleton_subset_iff.mpr ((V.mem_or_inv_mem f).resolve_left hfV))⟩
  rintro _ ⟨a, rfl⟩
  exact hL a

end ValuationSubring
