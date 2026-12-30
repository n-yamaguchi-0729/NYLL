/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Affine.StalkBaseChangeSections
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.SteinFactorization.IsIsoAppTop

/-! # Geometric connectedness from the pushforward of the structure sheaf -/

public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

/-- For a proper morphism with scalar pushforward, apply the affine Stein
criterion over each stalk and then pass to the residue field. -/
theorem geometricallyConnected_of_isProper_of_isIso_c
    {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [IsIso f.c] :
    GeometricallyConnected f := by
  apply (GeometricallyConnected.iff_geometricallyConnected_fiber f).mpr
  intro y
  let R : Type u := S.presheaf.stalk y
  let q : Spec (CommRingCat.of R) ⟶ S := S.fromSpecStalk y
  let fR : pullback f q ⟶ Spec (CommRingCat.of R) := pullback.snd f q
  let : IsIso fR.appTop :=
    isIso_appTop_pullback_fromSpecStalk_of_isIso_c f y
  let : GeometricallyConnected fR :=
    Stacks.SteinFactorization.geometricallyConnected_of_isIso_appTop fR
  let : MorphismProperty.RespectsIso (@GeometricallyConnected.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  let e := pullbackLeftPullbackSndIso f q (Spec.map (S.residue y))
  have hProjection : e.hom ≫ f.fiberToSpecResidueField y =
      pullback.snd fR (Spec.map (S.residue y)) :=
    pullbackLeftPullbackSndIso_hom_snd f q (Spec.map (S.residue y))
  apply ((show MorphismProperty Scheme.{u} from @GeometricallyConnected).cancel_left_of_respectsIso
    e.hom (f.fiberToSpecResidueField y)).mp
  rw [hProjection]
  infer_instance

end AlgebraicGeometry
