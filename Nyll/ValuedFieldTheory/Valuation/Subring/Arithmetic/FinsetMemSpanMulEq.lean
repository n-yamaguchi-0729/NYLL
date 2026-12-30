/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Localization.Integral
import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.CenterOverDVR
import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.LayerDVR

/-!
# Finite generators for unit-denominator presentations

Take the linear range of the finite normalization in the ambient field.
A generating set for this one submodule works simultaneously for every
numerator and denominator supplied by localization.
-/

@[expose] public section

namespace ValuationSubring

open AlgebraicCurves.Valuations.Proofs.DiscreteValuationLayer.GenLoc

private theorem span_of_normalization
    {D E L : Type*} [CommRing D] [Field E] [Field L] [Algebra D E] [Algebra D L]
    [Module.Finite D (integralClosure D E)]
    [IsDedekindDomain (integralClosure D E)] [IsFractionRing (integralClosure D E) E]
    (j : E →ₐ[D] L) (V : ValuationSubring E) (hV : V ≠ ⊤)
    (hm : ∀ d : D, algebraMap D E d ∈ V)
    (U : Subring L) (hu : ∀ y : L, y ∈ U ↔ ∃ x : E, x ∈ V ∧ j x = y) :
    ∃ G : Finset L, (G : Set L) ⊆ U ∧ ∀ c ∈ U, ∃ y z : L,
      y ∈ Submodule.span D (G : Set L) ∧ z ∈ Submodule.span D (G : Set L) ∧
      z ∈ U ∧ z⁻¹ ∈ U ∧ z ≠ 0 ∧ c * z = y := by
  let B := integralClosure D E
  let f : B →ₗ[D] L := (j.comp B.val).toLinearMap
  obtain ⟨G, hG⟩ := Submodule.fg_range f
  have hBV (b : B) : (b : E) ∈ V := (DVR.integralClosureHom V hm b).property
  have image (b : B) : f b ∈ U := (hu _).mpr ⟨b, hBV b, rfl⟩
  refine ⟨G, fun y hy ↦ ?_, fun c hc ↦ ?_⟩
  · have hy' : y ∈ LinearMap.range f := by
      rw [← hG]
      exact Submodule.subset_span hy
    obtain ⟨b, rfl⟩ := hy'
    exact image b
  · obtain ⟨x, hx, rfl⟩ := (hu c).mp hc
    obtain ⟨b, s, hs, hunit, h⟩ :=
      exists_frac_unit_of_mem_valuationSubring (B := B) V hBV hV x hx
    rw [hG]
    refine ⟨f b, f s, ⟨b, rfl⟩, ⟨s, rfl⟩, image s, ?_, ?_, ?_⟩
    · have hs' : (s : E)⁻¹ ∈ V :=
        Classical.byContradiction fun hi ↦ hunit (V.mem_nonunits_iff_or.mpr (Or.inr hi))
      exact (hu _).mpr ⟨_, hs', map_inv₀ j (s : E)⟩
    · exact (map_ne_zero_iff j j.injective).mpr
        ((map_ne_zero_iff _ (IsFractionRing.injective B E)).mpr hs)
    · exact (map_mul j x (s : E)).symm.trans (congrArg j h)

theorem exists_finset_forall_exists_mem_span_mul_eq_of_intermediateField_le
    {k L : Type*} [Field k] [Field L] [Algebra k L] [CharZero k] (A : ValuationSubring L)
    (K₀ K' : IntermediateField k L) [FiniteDimensional k ↥K₀] [FiniteDimensional k ↥K'] (hK : K₀ ≤
      K')
    (C : Subring L) (hCK₀ : ∀ c : L, c ∈ C ↔ c ∈ A ∧ c ∈ K₀) [IsDiscreteValuationRing ↥C]
    (C' : Subring L) (hC'K' : ∀ c : L, c ∈ C' ↔ c ∈ A ∧ c ∈ K')
    (t : L) (htC' : t ∈ C') (htinv : t⁻¹ ∉ C') :
    ∃ G : Finset L, (↑G ⊆ (C' : Set L)) ∧
      ∀ c : L, c ∈ C' → ∃ y z : L, y ∈ Submodule.span ↥C (G : Set L) ∧ z ∈ Submodule.span ↥C (G :
        Set L) ∧
        z ∈ C' ∧ z⁻¹ ∈ C' ∧ z ≠ 0 ∧ c * z = y := by
  let : Algebra C K₀ := (C.subtype.codRestrict K₀
    (fun c ↦ ((hCK₀ c).mp c.property).2)).toAlgebra
  have : IsFractionRing C K₀ := by
    apply isFractionRing_of_exists_eq_algebraMap_or_inv_eq_algebraMap_of_injective
    · intro x
      rcases A.mem_or_inv_mem (x : L) with hx | hx
      · exact ⟨⟨x, (hCK₀ _).mpr ⟨hx, x.property⟩⟩, Or.inl rfl⟩
      · exact ⟨⟨(x : L)⁻¹, (hCK₀ _).mpr ⟨hx, inv_mem x.property⟩⟩, Or.inr rfl⟩
    · exact fun _ _ h ↦ Subtype.ext (congrArg ((↑) : K₀ → L) h)
  let : Algebra K₀ K' := (IntermediateField.inclusion hK).toRingHom.toAlgebra
  let : Algebra C K' := ((algebraMap K₀ K').comp (algebraMap C K₀)).toAlgebra
  have : IsScalarTower C K₀ K' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower k K₀ K' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : FiniteDimensional K₀ K' := FiniteDimensional.right k K₀ K'
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap k K₀).injective
  have : PerfectField K₀ := PerfectField.ofCharZero
  have : Algebra.IsSeparable K₀ K' := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let B := integralClosure C K'
  have : Module.Finite C B := IsIntegralClosure.finite C K₀ K' B
  have : IsDedekindDomain B := integralClosure.isDedekindDomain C K₀ K'
  have : IsFractionRing B K' := integralClosure.isFractionRing_of_finite_extension K₀ K'
  let j : K' →ₐ[C] L := { (algebraMap K' L) with commutes' := fun _ ↦ rfl }
  let V := A.comap j.toRingHom
  have present (y : L) : y ∈ C' ↔ ∃ x : K', x ∈ V ∧ j x = y := by
    rw [hC'K']
    exact ⟨fun h ↦ ⟨⟨y, h.2⟩, h.1, rfl⟩, by rintro ⟨x, hx, rfl⟩; exact ⟨hx, x.property⟩⟩
  have hV : V ≠ ⊤ := by
    obtain ⟨x, _, hx⟩ := (present t).mp htC'
    intro h
    exact htinv ((present _).mpr ⟨x⁻¹, by rw [h]; exact mem_top _,
      (map_inv₀ j x).trans (congrArg Inv.inv hx)⟩)
  exact span_of_normalization j V hV (fun d ↦ ((hCK₀ d).mp d.property).1) C' present

end ValuationSubring
