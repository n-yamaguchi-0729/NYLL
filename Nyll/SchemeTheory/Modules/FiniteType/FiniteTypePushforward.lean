/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Sites.Over

public import Nyll.SchemeTheory.Modules.FiniteType.FiniteTypeLocality
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Finite generators along an adjunction

Move every member of a generating cover through the right adjoint. The
adjunction bijection gives a cover indexed by exactly the original family.
On each slice the counit supplies the map needed to transport its sections.
-/

@[expose] public section

noncomputable section

universe u v₁ v₂ u₁ u₂

open CategoryTheory Limits

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}} {D : Type u₂} [Category.{v₂} D]
  {K : GrothendieckTopology D} {S : Sheaf K RingCat.{u}}
  [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X, HasSheafify (K.over X) AddCommGrpCat.{u}]
  [∀ X, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  (G : D ⥤ C) [G.IsContinuous K J] [G.IsCocontinuous K J]
  (φ : S ⟶ (G.sheafPushforwardContinuous RingCat.{u} K J).obj R)

omit [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ X, HasSheafify (K.over X) AddCommGrpCat.{u}]
  [∀ X, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{u}] [G.IsContinuous K J] in
private theorem adjoint_cover [G.IsLeftAdjoint] {I : Type*} {X : I → C}
    (h : J.CoversTop X) : K.CoversTop (fun i => G.rightAdjoint.obj (X i)) := by
  intro Y
  apply K.superset_covering _ (G.cover_lift K J (h (G.obj Y)))
  rintro Z _ ⟨i, ⟨u⟩⟩
  exact ⟨i, ⟨(Adjunction.ofIsLeftAdjoint G).homEquiv Z (X i) u⟩⟩

lemma isFiniteType_pushforward_of_isLeftAdjoint
    (η : (SheafOfModules.pushforward φ).obj (unit R) ≅ unit S) [G.IsLeftAdjoint] [IsIso φ]
    [∀ X, (Over.post G).IsContinuous (K.over X) (J.over _)]
    [HasPullbacks C] [HasPullbacks D]
    {M : SheafOfModules.{u} R} (hM : M.IsFiniteType) :
    ((SheafOfModules.pushforward φ).obj M).IsFiniteType := by
  obtain ⟨q, fin⟩ := IsFiniteType.exists_localGeneratorsData M
  refine IsFiniteType.of_generating_cover _ _ (adjoint_cover (K := K) G q.coversTop) fun i => ?_
  let Y := q.X i
  let X := G.rightAdjoint.obj Y
  let H := Over.post (X := X) G ⋙ Over.map ((Adjunction.ofIsLeftAdjoint G).counit.app Y)
  have : (Over.map ((Adjunction.ofIsLeftAdjoint G).counit.app Y)).IsContinuous
      (J.over (G.obj X)) (J.over Y) :=
    J.instIsContinuousOverMapOver _
  have : (Over.map ((Adjunction.ofIsLeftAdjoint G).counit.app Y)).IsCocontinuous
      (J.over (G.obj X)) (J.over Y) :=
    J.instIsCocontinuousOverMapOver _
  have : H.IsContinuous (K.over X) (J.over Y) :=
    Functor.isContinuous_comp _ _ _ (J.over (G.obj X)) _
  have : H.IsCocontinuous (K.over X) (J.over Y) :=
    isCocontinuous_comp _ _ _ (J.over (G.obj X))
  let restrict := (Over.forget X).sheafPushforwardContinuous RingCat.{u} (K.over X) K
  let ring : S.over X ⟶
      (H.sheafPushforwardContinuous RingCat.{u} (K.over X) (J.over Y)).obj (R.over Y) :=
    restrict.map φ
  have : IsIso ring := inferInstanceAs (IsIso (restrict.map φ))
  let T := SheafOfModules.pushforward.{u} ring
  have : T.IsLeftAdjoint := isLeftAdjoint_pushforward_of_isIso ring
  let unitMap : unit (S.over X) ≅ T.obj (unit (R.over Y)) :=
    (overFunctor S X).mapIso η.symm
  exact ⟨(q.generators i).map T unitMap, ⟨(fin.isFiniteType i).finite⟩⟩

end SheafOfModules
