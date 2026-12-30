/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.CechObstruction
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackUnitIsoConjAppTopOneEqAppTop

/-! # Restriction of a unit automorphism along an open immersion -/

@[expose] public section

open CategoryTheory Opposite MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Restriction of the scalar of an automorphism is computed by
evaluating the automorphism on the restricted unit. -/
private theorem restrict_scalar {Y : Scheme.{u}} (W : Y.Opens)
    (ψ : 𝟙_ Y.Modules ≅ 𝟙_ Y.Modules) :
    W.topIso.hom (W.ι.appTop (ofUnitSection ⊤ (ψ.hom.app ⊤ (toUnitSection ⊤ 1)))) =
      ofUnitSection W (ψ.hom.app W (toUnitSection W 1)) := by
  have h := PresheafOfModules.naturality_apply ψ.hom.val
    (homOfLE (le_top : W ≤ ⊤)).op (1 : Y.presheaf.obj (op ⊤))
  erw [PresheafOfModules.unit_map_one] at h
  erw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp]
  exact h.symm

theorem unitAutSection_pullbackUnitIso_conj_opensI_eq_app_one
    {Y : Scheme.{u}} (W : Y.Opens)
    (ψ : SheafOfModules.unit Y.ringCatSheaf ≅ SheafOfModules.unit Y.ringCatSheaf) :
    Scheme.Modules.unitAutSection W
        ((Scheme.Modules.pullbackUnitIso W.ι).symm ≪≫ (Scheme.Modules.pullback W.ι).mapIso ψ ≪≫
          Scheme.Modules.pullbackUnitIso W.ι) =
      (ψ.hom.val.app (op W)).hom (1 : Y.presheaf.obj (op W)) := by
  refine Eq.trans (congrArg W.topIso.hom.hom
    (pullbackUnitIso_conj_app_top_one_eq_appTop W.ι ψ)) ?_
  exact restrict_scalar W ψ

end AlgebraicGeometry.Scheme.Modules
