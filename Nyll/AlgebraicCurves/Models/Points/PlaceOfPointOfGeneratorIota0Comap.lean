/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Construction

/-! # Contracting the valuation ring of a chart prime -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry IntermediateField IsDedekindDomain

namespace AlgebraicCurve.CurveModel

theorem contractHeightOne
    {K₀ K F₀ F : Type*} [Field K₀] [Field K] [Field F₀] [Field F] [Algebra K₀ F₀] [Algebra K F]
    {R₀ R : Type*} [CommRing R₀] [IsDedekindDomain R₀] [Algebra R₀ F₀] [IsFractionRing R₀ F₀]
    [Algebra K₀ R₀] [IsScalarTower K₀ R₀ F₀]
    [CommRing R] [IsDedekindDomain R] [Algebra R F] [IsFractionRing R F]
    [Algebra K R] [IsScalarTower K R F]
    (φ : F₀ →+* F) (ψ : R₀ →+* R) (hφψ : ∀ a : R₀, φ (algebraMap R₀ F₀ a) = algebraMap R F (ψ a))
    (w₀ : HeightOneSpectrum R₀) (w : HeightOneSpectrum R)
    (hw : w₀.asIdeal = w.asIdeal.comap ψ) :
    (Place.ofHeightOneSpectrum (K := K) w).toValuationSubring.toSubring.comap φ =
      (Place.ofHeightOneSpectrum (K := K₀) w₀).toValuationSubring.toSubring := by
  let V : Place K₀ F₀ := Place.ofHeightOneSpectrum w₀
  let W := (w.valuation F).valuationSubring.comap φ
  have incl : V.toValuationSubring ≤ W := by
    change (w₀.valuation F₀).valuationSubring.toSubring ≤
      (w.valuation F).valuationSubring.toSubring.comap φ
    rw [← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
      ← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
      HeightOneSpectrum.valuationSubringAtPrime_toSubring,
      HeightOneSpectrum.valuationSubringAtPrime_toSubring]
    rintro _ ⟨a, d, hd, rfl⟩
    refine ⟨ψ a, ψ d, ?_, ?_⟩
    · exact fun mem => hd (show d ∈ w₀.asIdeal by rw [hw]; exact mem)
    · rw [map_mul, map_inv₀, hφψ, hφψ]
  have proper : W ≠ ⊤ := by
    obtain ⟨a, ha, nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot w₀.ne_bot
    let b := algebraMap R₀ F₀ a
    have nonzero : φ b ≠ 0 := fun h => nz
      ((IsFractionRing.to_map_eq_zero_iff (K := F₀)).mp ((map_eq_zero φ).mp h))
    have small : w.valuation F (φ b) < 1 := by
      unfold b
      rw [hφψ, HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_lt_one_iff_mem]
      rw [hw] at ha
      exact ha
    intro all
    have mem : b⁻¹ ∈ W := all.symm ▸ (show b⁻¹ ∈ (⊤ : ValuationSubring F₀) from trivial)
    change w.valuation F (φ b⁻¹) ≤ 1 at mem
    rw [map_inv₀, Valuation.map_inv] at mem
    exact (not_lt_of_ge mem) ((one_lt_inv₀ ((Valuation.pos_iff _).mpr nonzero)).mpr small)
  exact congrArg ValuationSubring.toSubring
    (ValuationSubring.eq_of_le_of_ne_top V.toValuationSubring incl proper).symm

theorem placeOfPoint_ofGenerator_iota0_comap
    (K₀ : Type u) [Field K₀] {L₀ : Type u} [Field L₀] [Algebra K₀ L₀] (t₀ : L₀)
    (K : Type u) [Field K] {L : Type u} [Field L] [Algebra K L] (t : L)
    [CharZero K₀] [Fact (t₀ ≠ 0)] [FiniteDimensional K₀⟮t₀⟯ L₀] [FiniteDimensional K₀⟮t₀⁻¹⟯ L₀]
    [CharZero K] [Fact (t ≠ 0)] [FiniteDimensional K⟮t⟯ L] [FiniteDimensional K⟮t⁻¹⟯ L]
    (ht₀ : Transcendental K₀ t₀) (ht : Transcendental K t)
    (φ : L₀ →+* L) (ψ : chartRing K₀ ({t₀} : Set L₀) →+* chartRing K ({t} : Set L))
    (hφψ : ∀ a : chartRing K₀ ({t₀} : Set L₀), φ (a : L₀) = (ψ a : L))
    (xb : X₀ K t) (hxb : (ι₀ K t).base xb ∈ closedPoints (CurveModel.ofGenerator K t ht).C)
    (yb : X₀ K₀ t₀) (hyb : (ι₀ K₀ t₀).base yb ∈ closedPoints (CurveModel.ofGenerator K₀ t₀ ht₀).C)
    (h : yb.asIdeal = xb.asIdeal.comap ψ) :
    ((CurveModel.ofGenerator K t ht).placeOfPoint ⟨(ι₀ K t).base xb,
      hxb⟩).toValuationSubring.toSubring.comap φ =
      ((CurveModel.ofGenerator K₀ t₀ ht₀).placeOfPoint ⟨(ι₀ K₀ t₀).base yb,
        hyb⟩).toValuationSubring.toSubring := by
  change (gluedPlaceOfPoint K t ht ⟨(ι₀ K t).base xb, hxb⟩).toValuationSubring.toSubring.comap φ =
    (gluedPlaceOfPoint K₀ t₀ ht₀ ⟨(ι₀ K₀ t₀).base yb, hyb⟩).toValuationSubring.toSubring
  erw [gluedPlaceOfPoint_ι₀, gluedPlaceOfPoint_ι₀]
  exact contractHeightOne φ ψ hφψ _ _ h

end AlgebraicCurve.CurveModel
