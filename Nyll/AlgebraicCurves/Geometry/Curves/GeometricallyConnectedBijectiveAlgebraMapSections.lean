/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Schemes.Sections.BijectiveAlgebraMapAppTop
public import Nyll.SchemeTheory.Affine.ConnectedOfGlobalSections

/-! # Geometric connectedness tested on sections over fields -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

theorem geometricallyConnected_of_field_appTop {X Y : Scheme.{u}} (f : X ⟶ Y)
    (test : ∀ (K : Type u) [Field K] (t : Spec (.of K) ⟶ Y),
      Function.Bijective (pullback.snd f t).appTop) : GeometricallyConnected f := by
  constructor
  intro K _ t Z a b square
  apply square.isoPullback.hom.homeomorph.connectedSpace_iff.mpr
  let k := (Scheme.ΓSpecIso (.of K)).inv
  exact Scheme.connectedSpace_of_bijective_globalSections (pullback f t)
    (k ≫ (pullback.snd f t).appTop).hom
    ((test K t).comp (ConcreteCategory.bijective_of_isIso k))

theorem geometricallyConnected_of_bijective_algebraMap_sections
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      let _ := Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A),
        ⊤))) :
    GeometricallyConnected c := by
  exact geometricallyConnected_of_field_appTop c fun _ _ t =>
    bijective_appTop_pullback_snd_of_forall_bijective_algebraMap_sections R c hH0 t

end AlgebraicGeometry
