/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.SchemeTheory.FunctionFields.Functoriality

import Nyll.AlgebraicCurves.Models.FunctionFields.GermToFunctionFieldAppEq
import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceNaturality

/-! # Computing generic pullbacks from the cone of stalks -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve Opposite

universe u v

namespace AlgebraicCurves.Models.Proofs
namespace CurveModel_germ_app_eq_of_germ_eq_of_comp_eq_comp_of_fromSpecStalk_comp_eq

theorem rdt_germ_app_eq_of_fromSpecStalk_comp_eq {X : Scheme.{u}} [IsIntegral X] (h : X ⟶ X)
    (E : X.presheaf.stalk (genericPoint X) ⟶ X.presheaf.stalk (genericPoint X))
    (hh : X.fromSpecStalk (genericPoint X) ≫ h = Spec.map E ≫ X.fromSpecStalk (genericPoint X))
    (U : X.Opens) (hU : genericPoint X ∈ U) (hU' : genericPoint X ∈ h ⁻¹ᵁ U) (sec : X.presheaf.obj
      (op U)) :
    (X.presheaf.germ (h ⁻¹ᵁ U) (genericPoint X) hU').hom ((h.app U).hom sec) =
      E.hom ((X.presheaf.germ U (genericPoint X) hU).hom sec) := by
  obtain ⟨d, eq⟩ := canonicalOfSquare h E.hom hh
  exact (h.functionFieldMap_germ d U hU hU' sec).symm.trans (DFunLike.congr_fun eq _)

end CurveModel_germ_app_eq_of_germ_eq_of_comp_eq_comp_of_fromSpecStalk_comp_eq
end AlgebraicCurves.Models.Proofs

namespace AlgebraicCurve.CurveModel

theorem germ_app_eq_of_germ_eq_of_comp_eq_comp_of_fromSpecStalk_comp_eq
    {K : Type u} [Field K] {L : Type u} [Field L] [Algebra K L] (M : CurveModel K L)
    {Y : Scheme.{u}} [IsIntegral Y] (φ : Y ⟶ M.C) (hφ : φ.base (genericPoint Y) = genericPoint M.C)
    (j : L →+* Y.functionField)
    (hpin : ∀ (x : L) (U : M.C.Opens) (hU : genericPoint M.C ∈ U) (hU' : genericPoint Y ∈ φ ⁻¹ᵁ U)
        (sec : M.C.presheaf.obj (op U)),
        (M.C.presheaf.germ U (genericPoint M.C) hU).hom sec = M.ffEquiv x →
        (Y.presheaf.germ (φ ⁻¹ᵁ U) (genericPoint Y) hU').hom ((φ.app U).hom sec) = j x)
    (V : L ≃ₐ[K] L) (h : M.C ⟶ M.C)
    (hh : M.C.fromSpecStalk (genericPoint M.C) ≫ h =
      Spec.map (CommRingCat.ofHom
        (M.ffEquiv.toRingHom.comp ((V : L →ₐ[K] L).toRingHom.comp M.ffEquiv.symm.toRingHom))) ≫
        M.C.fromSpecStalk (genericPoint M.C))
    (a : Y ⟶ Y) (ha₀ : a.base (genericPoint Y) = genericPoint Y) (ha : a ≫ φ = φ ≫ h) :
    ∀ (x : L) (U : Y.Opens) (hU : genericPoint Y ∈ U) (hU' : genericPoint Y ∈ a ⁻¹ᵁ U)
      (sec : Y.presheaf.obj (op U)),
      (Y.presheaf.germ U (genericPoint Y) hU).hom sec = j x →
      (Y.presheaf.germ (a ⁻¹ᵁ U) (genericPoint Y) hU').hom ((a.app U).hom sec) = j (V x) := by
  obtain ⟨dh, pull⟩ := canonicalOfSquare h
    (M.ffEquiv.toRingHom.comp (V.toAlgHom.toRingHom.comp M.ffEquiv.symm.toRingHom)) hh
  have da := a.denseRange_iff_map_genericPoint_eq.mpr ha₀
  have dφ := φ.denseRange_iff_map_genericPoint_eq.mpr hφ
  have comm : (a.denseFieldMap da).comp (φ.denseFieldMap dφ) =
      (φ.denseFieldMap dφ).comp (h.denseFieldMap dh) := by
    rw [EtaleFundamentalGroups.functionFieldMap_comp_of_dense,
      EtaleFundamentalGroups.functionFieldMap_comp_of_dense]
    exact Scheme.Hom.functionFieldMap_congr _ _ ha _ _
  have pin (b : L) : φ.denseFieldMap dφ (M.ffEquiv b) = j b := by
    obtain ⟨W, hw, t, ht⟩ := M.C.presheaf.exists_germ_eq (M.ffEquiv b)
    have mem : genericPoint Y ∈ φ ⁻¹ᵁ W := (Scheme.Hom.mem_preimage _).mpr (hφ.symm ▸ hw)
    exact (congrArg (φ.denseFieldMap dφ) ht.symm).trans
      ((φ.functionFieldMap_germ dφ W hw mem t).trans (hpin b W hw mem t ht))
  intro b U hu hv s hs
  rw [← a.functionFieldMap_germ da U hu hv s, hs, ← pin b, ← pin (V b)]
  refine (DFunLike.congr_fun comm (M.ffEquiv b)).trans (congrArg (φ.denseFieldMap dφ) ?_)
  rw [pull]
  change M.ffEquiv (V (M.ffEquiv.symm (M.ffEquiv b))) = _
  rw [RingEquiv.symm_apply_apply]

end AlgebraicCurve.CurveModel
