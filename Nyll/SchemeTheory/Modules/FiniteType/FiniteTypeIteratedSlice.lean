/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.FiniteType.FiniteTypePushforward
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.Over

/-!
# Comparing finite generators on iterated slices

Both directions follow by applying finite generation along left adjoints.
The inverse direction then uses the unit of the module equivalence.
-/

@[expose] public section

noncomputable section

universe u v₁ v₂ u₁ u₂

open CategoryTheory Limits

namespace SheafOfModules

private theorem post_continuous_of_equivalence
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) (e : C ≌ D)
    [e.functor.IsDenseSubsite J K] (W : C) :
    (Over.post (X := W) e.functor).IsContinuous (J.over W) (K.over (e.functor.obj W)) :=
  Functor.isContinuous_of_coverPreserving
    (compatiblePreservingOfFlat _ (Over.post (X := W) e.functor))
    (CoverPreserving.overPost W (Functor.IsDenseSubsite.coverPreserving J K e.functor))

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
  {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [∀ X Y, HasSheafify ((J.over X).over Y) AddCommGrpCat.{u}]
  [∀ X Y, ((J.over X).over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X Y Z, HasSheafify (((J.over X).over Y).over Z) AddCommGrpCat.{u}]
  [∀ X Y Z, (((J.over X).over Y).over Z).WEqualsLocallyBijective AddCommGrpCat.{u}]

theorem IsFiniteType.iteratedSlice_forward (M : SheafOfModules.{u} R)
    {X : C} (f : Over X) (hM : (M.over f.left).IsFiniteType) :
    ((M.over X).over f).IsFiniteType := by
  have := post_continuous_of_equivalence ((J.over X).over f) (J.over f.left) f.iteratedSliceEquiv
  let e : ((R.over X).over f) ≅
      (f.iteratedSliceEquiv.functor.sheafPushforwardContinuous RingCat.{u} _ _).obj
        (R.over f.left) := Iso.refl _
  have : IsIso e.hom := e.isIso_hom
  exact isFiniteType_pushforward_of_isLeftAdjoint f.iteratedSliceEquiv.functor
    (R := R.over f.left) (S := (R.over X).over f) (M := M.over f.left)
    e.hom (Iso.refl _) hM

theorem IsFiniteType.iteratedSlice_backward (M : SheafOfModules.{u} R)
    {X : C} (f : Over X) (hM : ((M.over X).over f).IsFiniteType) :
    (M.over f.left).IsFiniteType := by
  let E := sliceModuleEquivalence R f
  apply IsFiniteType.of_sheaf_iso (E.unitIso.app (M.over f.left)).symm
  have : f.iteratedSliceEquiv.symm.functor.IsDenseSubsite
      (J.over f.left) ((J.over X).over f) :=
    inferInstanceAs (f.iteratedSliceEquiv.inverse.IsDenseSubsite
      (J.over f.left) ((J.over X).over f))
  have cont := post_continuous_of_equivalence
    (J.over f.left) ((J.over X).over f) f.iteratedSliceEquiv.symm
  let e : (R.over f.left) ≅
      (f.iteratedSliceEquiv.symm.functor.sheafPushforwardContinuous RingCat.{u} _ _).obj
        ((R.over X).over f) := Iso.refl _
  have : IsIso e.hom := e.isIso_hom
  exact isFiniteType_pushforward_of_isLeftAdjoint f.iteratedSliceEquiv.symm.functor
    (R := (R.over X).over f) (S := R.over f.left) (M := (M.over X).over f)
    e.hom (Iso.refl _) hM

theorem isQuasicoherent_iteratedSlice_forward (M : SheafOfModules.{u} R)
    {X : C} (f : Over X) (hM : (M.over f.left).IsQuasicoherent) :
    ((M.over X).over f).IsQuasicoherent := by
  have := post_continuous_of_equivalence ((J.over X).over f) (J.over f.left) f.iteratedSliceEquiv
  let e : ((R.over X).over f) ≅
      (f.iteratedSliceEquiv.functor.sheafPushforwardContinuous RingCat.{u} _ _).obj
        (R.over f.left) := Iso.refl _
  have : IsIso e.hom := e.isIso_hom
  exact isQuasicoherent_pushforward_of_isLeftAdjoint f.iteratedSliceEquiv.functor
    (R := R.over f.left) (S := (R.over X).over f) (M := M.over f.left)
    e.hom (Iso.refl _)

end SheafOfModules
