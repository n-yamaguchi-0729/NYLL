/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Construction
public import Nyll.AlgebraicCurves.Models.Points.PlaceOfPointOfGeneratorIota0Comap

/-! # Contracting the prime at infinity -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry IntermediateField IsDedekindDomain

namespace AlgebraicCurve.CurveModel

theorem placeOfPoint_ofGenerator_iotaInf_comap
    (K₀ : Type u) [Field K₀] {L₀ : Type u} [Field L₀] [Algebra K₀ L₀] (t₀ : L₀)
    (K : Type u) [Field K] {L : Type u} [Field L] [Algebra K L] (t : L)
    [CharZero K₀] [Fact (t₀ ≠ 0)] [FiniteDimensional K₀⟮t₀⟯ L₀] [FiniteDimensional K₀⟮t₀⁻¹⟯ L₀]
    [CharZero K] [Fact (t ≠ 0)] [FiniteDimensional K⟮t⟯ L] [FiniteDimensional K⟮t⁻¹⟯ L]
    (ht₀ : Transcendental K₀ t₀) (ht : Transcendental K t)
    (φ : L₀ →+* L) (ψ : chartRing K₀ ({t₀⁻¹} : Set L₀) →+* chartRing K ({t⁻¹} : Set L))
    (hφψ : ∀ a : chartRing K₀ ({t₀⁻¹} : Set L₀), φ (a : L₀) = (ψ a : L))
    (x : closedPoints (CurveModel.ofGenerator K t ht).C)
    (xb : XInf K t) (hxb : (ιInf K t).base xb = x.val)
    (y : closedPoints (CurveModel.ofGenerator K₀ t₀ ht₀).C)
    (yb : XInf K₀ t₀) (hyb : (ιInf K₀ t₀).base yb = y.val)
    (h : yb.asIdeal = xb.asIdeal.comap ψ) :
    ((CurveModel.ofGenerator K t ht).placeOfPoint x).toValuationSubring.toSubring.comap φ =
      ((CurveModel.ofGenerator K₀ t₀ ht₀).placeOfPoint y).toValuationSubring.toSubring := by
  change (gluedPlaceOfPoint K t ht x).toValuationSubring.toSubring.comap φ =
    (gluedPlaceOfPoint K₀ t₀ ht₀ y).toValuationSubring.toSubring
  rw [gluedPlaceOfPoint_ιInf K t ht x xb hxb,
    gluedPlaceOfPoint_ιInf K₀ t₀ ht₀ y yb hyb]
  exact contractHeightOne φ ψ hφψ _ _ h

end AlgebraicCurve.CurveModel
