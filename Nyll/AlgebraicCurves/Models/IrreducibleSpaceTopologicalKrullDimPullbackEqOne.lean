/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed
public import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.SmoothOfRelativeDimensionTopologicalKrullDimPreimageSingletonEq

import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension

/-! # Geometry of a further scalar extension of a model -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicCurve.CurveModel.irreducibleSpace_and_topologicalKrullDim_pullback_eq_one
    {K₁ : Type} [Field K₁] [IsAlgClosed K₁] {F : Type} [Field F] [Algebra K₁ F]
    (𝔐 : AlgebraicCurve.CurveModel K₁ F)
    {B : Type} [CommRing B] (X : Scheme.{0}) (πX : X ⟶ Spec (CommRingCat.of B))
    (sbar : Spec (CommRingCat.of K₁) ⟶ Spec (CommRingCat.of B))
    (e𝔐 : 𝔐.C ⟶ Limits.pullback πX sbar) [IsIso e𝔐]
    (he𝔐 : e𝔐 ≫ Limits.pullback.snd πX sbar = 𝔐.toBase)
    (k : Type) [Field k] (j : K₁ →+* k) :
    IrreducibleSpace ↑(Limits.pullback πX (Spec.map (CommRingCat.ofHom j) ≫ sbar)) ∧
    topologicalKrullDim ↑(Limits.pullback πX (Spec.map (CommRingCat.ofHom j) ≫ sbar)) = 1 ∧
    LocallyOfFiniteType (Limits.pullback.snd πX (Spec.map (CommRingCat.ofHom j) ≫ sbar)) ∧
    QuasiCompact (Limits.pullback.snd πX (Spec.map (CommRingCat.ofHom j) ≫ sbar)) := by
  let b := Spec.map (CommRingCat.ofHom j)
  let f := pullback.snd πX (b ≫ sbar)
  have model : IsPullback (e𝔐 ≫ pullback.fst πX sbar) 𝔐.toBase πX sbar := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso e𝔐) rfl he𝔐
    rw [Category.assoc, pullback.condition, ← Category.assoc, he𝔐]
  have square := (IsPullback.of_hasPullback πX (b ≫ sbar)).of_right' model
  have : IsProper f := MorphismProperty.of_isPullback (P := @IsProper) square 𝔐.isProper
  have : SmoothOfRelativeDimension 1 f :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback square 𝔐.smooth
  have : GeometricallyIrreducible f := MorphismProperty.of_isPullback
    (P := @GeometricallyIrreducible) square
    (geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed K₁ _ 𝔐.toBase)
  have irr : IrreducibleSpace ↑(Limits.pullback πX (b ≫ sbar)) :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton (f := f)
  refine ⟨irr, ?_, inferInstanceAs (LocallyOfFiniteType f), inferInstanceAs (QuasiCompact f)⟩
  simpa only [Nat.cast_one] using topologicalKrullDim_eq_of_smoothOfRelativeDimension f 1
