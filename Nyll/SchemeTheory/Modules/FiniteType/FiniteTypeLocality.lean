/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.CategoryTheory.Sites.CoversTop.Over
import Mathlib.Tactic.Choose

/-!
# Testing finite generation on covers

A covering family of objects with finite generators suffices, regardless
of the universe of the cover. On an iterated slice we return to the
underlying object by the inverse of the unit of the slice equivalence.
-/

@[expose] public section

noncomputable section

universe w u v₁ u₁

open CategoryTheory Limits

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}
  [∀ X, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Reduce the index universe without changing the generators. -/
lemma LocalGeneratorsData.isFiniteType {M : SheafOfModules.{u} R}
    (q : LocalGeneratorsData.{w} M) (hq : q.IsFiniteType) : M.IsFiniteType :=
  ⟨q.shrink, ⟨fun i => hq.isFiniteType i.property.choose⟩⟩

/-- The witnesses for the different members of a cover may be chosen independently. -/
theorem IsFiniteType.of_generating_cover (M : SheafOfModules.{u} R)
    {I : Type w} (X : I → C) (cover : J.CoversTop X)
    (gen : ∀ i, ∃ s : (M.over (X i)).GeneratingSections, s.IsFiniteType) :
    M.IsFiniteType := by
  let data : LocalGeneratorsData.{w} M :=
    ⟨I, X, cover, fun i => (gen i).choose⟩
  exact data.isFiniteType ⟨fun i => (gen i).choose_spec⟩

lemma IsFiniteType.of_sheaf_iso {M N : SheafOfModules.{u} R}
    (e : M ≅ N) (hM : M.IsFiniteType) : N.IsFiniteType := by
  obtain ⟨q, fin⟩ := IsFiniteType.exists_localGeneratorsData M
  refine IsFiniteType.of_generating_cover N q.X q.coversTop fun i => ?_
  let a := GeneratingSections.equivOfIso ((overFunctor R (q.X i)).mapIso e)
  exact ⟨a (q.generators i), ⟨(fin.isFiniteType i).finite⟩⟩

variable [∀ X Y, HasSheafify ((J.over X).over Y) AddCommGrpCat.{u}]
  [∀ X Y, ((J.over X).over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The unit at a direct restriction identifies it with the result of
restricting twice and returning along the inverse equivalence. -/
noncomputable def sliceModuleEquivalence (R : Sheaf J RingCat.{u}) {X : C} (U : Over X) :
    SheafOfModules.{u} (R.over U.left) ≌ SheafOfModules.{u} ((R.over X).over U) :=
  pushforwardPushforwardEquivalence U.iteratedSliceEquiv
    (S := (R.over X).over U) (R := R.over U.left) (𝟙 _) (𝟙 _)
    (by ext : 2; exact funext fun _ => R.obj.map_id _)
    (by ext : 2; exact funext fun _ => R.obj.map_id _)

lemma IsFiniteType.of_coversTop (M : SheafOfModules.{u} R) {I : Type w}
    (X : I → C) (hX : J.CoversTop X)
    (hM : ∀ i, (M.over (X i)).IsFiniteType) : M.IsFiniteType := by
  have localData (i : I) :
      ∃ q : LocalGeneratorsData.{max u₁ v₁} (M.over (X i)), q.IsFiniteType := by
    have : (M.over (X i)).IsFiniteType := hM i
    exact IsFiniteType.exists_localGeneratorsData _
  choose q fin using localData
  apply IsFiniteType.of_generating_cover M _ (hX.over fun i => (q i).coversTop)
  rintro ⟨i, j⟩
  let U := (q i).X j
  let E := sliceModuleEquivalence R U
  let t := ((q i).generators j).map E.inverse (Iso.refl _)
  let back := E.unitIso.app (M.over U.left)
  let epi : Epi back.inv := by unfold back; infer_instance
  exact ⟨@GeneratingSections.ofEpi _ _ _ _ _ _ _ _ t back.inv epi,
    ⟨((fin i).isFiniteType j).finite⟩⟩

end SheafOfModules
