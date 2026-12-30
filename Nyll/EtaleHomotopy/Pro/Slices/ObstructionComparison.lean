/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Slices.ObstructionPullback

/-!
# Extension of solutions along a pro-map

Injectivity in the obstruction group gives an initial solution on the
target. Surjectivity in the acting group permits correcting it to match
any given solution on the source. Injectivity in the acting group gives
uniqueness of the resulting solution class.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe w t v u s r r'

namespace EtaleHomotopy.Pro.Slice.Obstruction

variable {C : Type u} [Category.{v} C] {S : C} {A : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{r}}
  {B : (Over S)ᵒᵖ ⥤ AddCommGrpCat.{r'}} {F : (Over S)ᵒᵖ ⥤ Type s}
  (D : Obstruction A B F) {P Q : Pro.{w, t} C} {i : P.I} {j : Q.I}
  {b : P.diagram.obj i ⟶ S} {c : Q.diagram.obj j ⟶ S}
  (f : P ⟶ Q) (h : f.pull (Q.stage j c) = P.stage i b)

include D

/-- Extending a solution uses surjectivity in the acting group and
injectivity in the obstruction group. -/
theorem surjective_pullback
    (ha : Function.Surjective (pullback (A ⋙ AddCommGrpCat.uliftFunctor.{max w t}) f h))
    (hb : Function.Injective (pullback (B ⋙ AddCommGrpCat.uliftFunctor.{max w t}) f h)) :
    Function.Surjective (pullback (F ⋙ uliftFunctor.{max w t}) f h) := by
  intro x
  let p := pullback (F ⋙ uliftFunctor.{max w t}) f h
  have hz : D.obstructionClass Q c = 0 := by
    apply hb
    rw [D.pullback_obstructionClass f h, map_zero]
    exact (D.nonempty_solutions_iff P b).mp ⟨x⟩
  obtain ⟨y⟩ := (D.nonempty_solutions_iff Q c).mpr hz
  obtain ⟨a, e⟩ := D.exists_difference P b (p y) x
  obtain ⟨d, hd⟩ := ha a
  obtain ⟨z, q⟩ := D.exists_translate Q c d y
  exact ⟨z, ((q.pull f h).eq_iff e).mpr hd⟩

/-- Agreement of two solutions after pullback is detected by injectivity
in the acting group. -/
theorem injective_pullback
    (ha : Function.Injective (pullback (A ⋙ AddCommGrpCat.uliftFunctor.{max w t}) f h)) :
    Function.Injective (pullback (F ⋙ uliftFunctor.{max w t}) f h) := by
  intro x y he
  obtain ⟨a, e⟩ := D.exists_difference Q c x y
  apply ((D.translates_zero Q c x).eq_iff e).mpr
  apply ha
  rw [map_zero]
  exact ((D.translates_zero P b _).eq_iff (e.pull f h)).mp he

/-- An isomorphism in the acting group and a monomorphism in the
obstruction group suffice for bijectivity on solution classes. -/
theorem bijective_pullback
    (ha : Function.Bijective (pullback (A ⋙ AddCommGrpCat.uliftFunctor.{max w t}) f h))
    (hb : Function.Injective (pullback (B ⋙ AddCommGrpCat.uliftFunctor.{max w t}) f h)) :
    Function.Bijective (pullback (F ⋙ uliftFunctor.{max w t}) f h) :=
  ⟨D.injective_pullback f h ha.injective, D.surjective_pullback f h ha.surjective hb⟩

/-- A comparison preserving both continuous cohomology groups also
preserves the solutions in the continuous extension. -/
theorem isIso_pullback
    [IsIso (pullback (A ⋙ AddCommGrpCat.uliftFunctor.{max w t}) f h)]
    [IsIso (pullback (B ⋙ AddCommGrpCat.uliftFunctor.{max w t}) f h)] :
    IsIso (pullback (F ⋙ uliftFunctor.{max w t}) f h) := by
  apply (CategoryTheory.isIso_iff_bijective _).mpr
  exact D.bijective_pullback f h ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance)
    ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance).injective

end EtaleHomotopy.Pro.Slice.Obstruction
