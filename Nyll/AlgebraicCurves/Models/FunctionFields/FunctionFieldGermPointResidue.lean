/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic

/-! # The affine chart homomorphism on a point stalk -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u v

namespace AlgebraicCurve.CurveModel

theorem chartStalkSquare {X Y : Scheme.{u}} (f : X ⟶ Y) {B : Type u} [CommRing B]
    (ι : Spec (.of B) ⟶ Y) [IsOpenImmersion ι] (x : X) (hx : f x ∈ ι ''ᵁ ⊤) :
    Spec.map (((Scheme.ΓSpecIso (.of B)).inv ≫ (ι.appIso ⊤).inv) ≫
      f.app (ι ''ᵁ ⊤) ≫ X.presheaf.germ (f ⁻¹ᵁ (ι ''ᵁ ⊤)) x hx) ≫ ι =
        X.fromSpecStalk x ≫ f := by
  have aff : IsAffineOpen (ι ''ᵁ ⊤) := by
    rw [Scheme.Hom.image_top_eq_opensRange]
    exact isAffineOpen_opensRange ι
  have chart : Spec.map (ι.appIso ⊤).hom ≫ aff.fromSpec =
      Spec.map (Scheme.ΓSpecIso (.of B)).inv ≫ ι := by
    rw [Scheme.Hom.appIso_hom', ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
    exact IsAffineOpen.SpecMap_appLE_fromSpec ι aff (isAffineOpen_top _) _
  have localize : Spec.map (Y.presheaf.germ (ι ''ᵁ ⊤) (f x) hx) ≫ aff.fromSpec =
      Y.fromSpecStalk (f x) := aff.fromSpecStalk_eq_fromSpecStalk hx
  rw [← f.germ_stalkMap (ι ''ᵁ ⊤) x hx, Spec.map_comp, Category.assoc,
    Spec.map_comp (Scheme.ΓSpecIso (.of B)).inv, Category.assoc, ← chart,
      ← Category.assoc (Spec.map (ι.appIso ⊤).inv),
    ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id, Category.id_comp,
    Spec.map_comp, Category.assoc, localize, Scheme.SpecMap_stalkMap_fromSpecStalk]

end AlgebraicCurve.CurveModel
