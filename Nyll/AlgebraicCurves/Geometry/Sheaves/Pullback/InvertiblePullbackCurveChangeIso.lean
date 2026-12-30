/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Iso
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.Pullback
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackIsoMilnorSquare
public import Nyll.AlgebraicCurves.Geometry.Schemes.Sections.IsClosedImmersionAppCurveChangeInjective

/-! # Patching a line bundle after extending a reduced closed cover -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
  AlgebraicGeometry.RelPicard

section
attribute [local instance] closed_curveChange

theorem
_root_.AlgebraicGeometry.Scheme.Modules.exists_isInvertible_pullback_curveChange_iso_of_closedCover
    {k : Type u} [Field k] {X Y₁ Y₂ Z : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k)) (hXred :
      IsReduced X)
    (y₁ : Y₁ ⟶ Spec (CommRingCat.of k)) (y₂ : Y₂ ⟶ Spec (CommRingCat.of k)) (z : Z ⟶ Spec
      (CommRingCat.of k))
    (i₁ : SchemeHomOver y₁ x)
      (i₂ : SchemeHomOver y₂ x) [IsClosedImmersion i₁.val] [IsClosedImmersion
      i₂.val]
    (hjs : ∀ p : X, p ∈ Set.range i₁.val.base ∨ p ∈ Set.range i₂.val.base)
    (j₁ : SchemeHomOver z y₁) (j₂ : SchemeHomOver z y₂)
      (hZ : IsPullback j₁.val j₂.val i₁.val i₂.val)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of k))
    (hsq : curveChange j₁.val j₁.property t ≫ curveChange i₁.val i₁.property t =
      curveChange j₂.val j₂.property t ≫
      curveChange i₂.val i₂.property t)
    (L₁ : (Limits.pullback y₁ t).Modules) (hL₁ : Scheme.Modules.IsInvertible L₁)
    (L₂ : (Limits.pullback y₂ t).Modules) (hL₂ : Scheme.Modules.IsInvertible L₂)
    (φ : (Scheme.Modules.pullback (curveChange j₁.val j₁.property t)).obj L₁ ≅
      (Scheme.Modules.pullback (curveChange j₂.val j₂.property t)).obj L₂) :
    ∃ (L : (Limits.pullback x t).Modules), Scheme.Modules.IsInvertible L ∧
      ∃ (α₁ : (Scheme.Modules.pullback (curveChange i₁.val i₁.property t)).obj L ≅ L₁)
        (α₂ : (Scheme.Modules.pullback (curveChange i₂.val i₂.property t)).obj L ≅ L₂),
        (Scheme.Modules.pullback (curveChange j₁.val j₁.property t)).map α₁.hom ≫ φ.hom =
          ((Scheme.Modules.pullbackComp (curveChange j₁.val j₁.property t)
            (curveChange i₁.val i₁.property t)).app
            L).hom ≫
            ((Scheme.Modules.pullbackCongr hsq).app L).hom ≫
            ((Scheme.Modules.pullbackComp (curveChange j₂.val j₂.property t)
              (curveChange i₂.val i₂.property t)).app
              L).inv ≫
            (Scheme.Modules.pullback (curveChange j₂.val j₂.property t)).map α₂.hom := by
  have square := intersection_curveChange t i₁ i₂ j₁ j₂ hZ
  have : IsClosedImmersion (curveChange j₂.val j₂.property t) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) square inferInstance
  refine Scheme.Modules.exists_isInvertible_pullback_iso_of_milnorSquare
    _ _ _ _ hsq ?_ L₁ hL₁ L₂ hL₂ φ
  exact IsClosedImmersion.app_curveChange_injective_and_exists_of_app_eq_of_isReduced
    x hXred y₁ y₂ z i₁ i₂ hjs j₁ j₂ hZ t hsq

end
