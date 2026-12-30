/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackCone
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.CategoryTheory.Yoneda
public import Nyll.SchemeTheory.CategoryTheory.OverTotalPresheaf
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Yoneda
import Mathlib.AlgebraicGeometry.Pullbacks

/-! # Restriction of the total presheaf to an open base -/

@[expose] public section

namespace CategoryTheory.Functor

open Limits Opposite AlgebraicGeometry

universe u

theorem exists_overTotal_chart_relative_isOpenImmersion_of_representableBy_over_map
    {S U : Scheme.{u}} (j : U ⟶ S) [IsOpenImmersion j]
    (G : (Over S)ᵒᵖ ⥤ Type (u + 1))
    {Y : Scheme.{u}} (p : Y ⟶ U) (e : ((Over.map j).op ⋙ G).RepresentableBy (Over.mk p)) :
    ∃ φ : uliftYoneda.{u + 1}.obj Y ⟶ G.overTotal,
      (∀ {T : Scheme.{u}} (y : T ⟶ Y),
        uliftYonedaEquiv (uliftYoneda.{u + 1}.map y ≫ φ) =
          ⟨(y ≫ p) ≫ j, e.homEquiv (Over.homMk y rfl : Over.mk (y ≫ p) ⟶ Over.mk p)⟩) ∧
      MorphismProperty.relative uliftYoneda.{u + 1} @IsOpenImmersion φ ∧
      ∀ {T : Scheme.{u}} (x : uliftYoneda.{u + 1}.obj T ⟶ G.overTotal),
        Set.range ((uliftYonedaEquiv x).1).base ⊆ Set.range j.base →
        ∃ ψ : T ⟶ Y, uliftYoneda.{u + 1}.map ψ ≫ φ = x := by
  let φ : uliftYoneda.{u + 1}.obj Y ⟶ G.overTotal :=
    uliftYonedaEquiv.symm ⟨p ≫ j, e.homEquiv (𝟙 _)⟩
  let π : G.overTotal ⟶ uliftYoneda.{u + 1}.obj S :=
    { app := fun _ => TypeCat.ofHom fun a => ⟨a.1⟩
      naturality := fun _ _ _ => rfl }
  have eval {T : Scheme.{u}} (t : T ⟶ U) (a : Over.mk t ⟶ Over.mk p) :
      φ.app (op T) ⟨a.left⟩ = ⟨t ≫ j, e.homEquiv a⟩ := by
    refine OverTotal.ext' ?_ ?_
    · change a.left ≫ p ≫ j = t ≫ j
      rw [← Category.assoc, show a.left ≫ p = t from Over.w a]
    · rw [e.homEquiv_eq a]
      exact map_op_map_op_apply_eq_map_op _ _ ((Over.map j).map a)
        (Category.id_comp a.left) _
  have section_eq {T : Scheme.{u}} (y : T ⟶ Y) :
      uliftYonedaEquiv (uliftYoneda.{u + 1}.map y ≫ φ) =
        ⟨(y ≫ p) ≫ j, e.homEquiv (Over.homMk y rfl : Over.mk (y ≫ p) ⟶ Over.mk p)⟩ := by
    change φ.app (op T) ⟨𝟙 T ≫ y⟩ = _
    rw [Category.id_comp]
    exact eval (y ≫ p) (Over.homMk y rfl)
  have square : IsPullback (uliftYoneda.{u + 1}.map p) φ
      (uliftYoneda.{u + 1}.map j) π := by
    apply IsPullback.of_forall_isPullback_app
    rintro ⟨T⟩
    refine (Types.isPullback_iff _ _ _ _).mpr ⟨?_, ?_, ?_⟩
    · apply TypeCat.homEquiv.injective
      funext y
      exact congrArg ULift.up (Category.assoc y.down p j)
    · intro a b hab
      have base : b.down ≫ p = a.down ≫ p := congrArg ULift.down hab.1.symm
      let i : Over.mk (a.down ≫ p) ⟶ Over.mk p := Over.homMk a.down rfl
      let k : Over.mk (a.down ≫ p) ⟶ Over.mk p := Over.homMk b.down base
      have same := (eval _ i).symm.trans (hab.2.trans (eval _ k))
      have eq : i = k := e.homEquiv.injective (eq_of_heq (Sigma.mk.inj same).2)
      apply ULift.ext
      exact congrArg (fun m => m.left) eq
    · rintro ⟨t⟩ ⟨s, x⟩ h
      have hs : t ≫ j = s := congrArg ULift.down h
      subst s
      let a : Over.mk t ⟶ Over.mk p := e.homEquiv.symm x
      refine ⟨⟨a.left⟩, congrArg ULift.up (show a.left ≫ p = t from Over.w a), ?_⟩
      exact (eval t a).trans (congrArg (fun z => (⟨t ≫ j, z⟩ : G.OverTotal T))
        ((e.homEquiv (X := Over.mk t)).apply_symm_apply x))
  refine ⟨φ, section_eq, ?_, ?_⟩
  · have : MorphismProperty.IsStableUnderBaseChange
        (MorphismProperty.relative uliftYoneda.{u + 1}
          (@IsOpenImmersion : MorphismProperty Scheme.{u})) :=
      MorphismProperty.relative_isStableUnderBaseChange _
    exact MorphismProperty.of_isPullback
      (P := MorphismProperty.relative uliftYoneda.{u + 1} @IsOpenImmersion) square
      (MorphismProperty.relative_map (P := @IsOpenImmersion) (inferInstanceAs (IsOpenImmersion j)))
  · intro T x hx
    let t := IsOpenImmersion.lift j (uliftYonedaEquiv x).1 hx
    have comm : uliftYoneda.{u + 1}.map t ≫ uliftYoneda.{u + 1}.map j = x ≫ π := by
      rw [← Functor.map_comp, show t ≫ j = _ from IsOpenImmersion.lift_fac j _ hx]
      apply uliftYonedaEquiv.injective
      exact congrArg ULift.up (Category.id_comp (uliftYonedaEquiv x).1)
    obtain ⟨a, ha⟩ := uliftYoneda.{u + 1}.map_surjective (square.lift _ _ comm)
    exact ⟨a, by rw [ha, IsPullback.lift_snd]⟩

end CategoryTheory.Functor
