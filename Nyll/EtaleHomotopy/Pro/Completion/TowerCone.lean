/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Completion.ProNaturality

/-!
# Cones on towers and restriction to a tail

A functorial cone on a tower gives a natural map to its extension on
pro-objects. It is an isomorphism when the cone legs are invertible
on an initial subsystem. In particular, a finite number of exceptional
degrees at the start of a tower do not affect the result.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe w t v u v' u'

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- A strict comparison is invertible if it is levelwise invertible after
an initial change of target index and the composite index is initial. -/
theorem isIso_strict_of_initial {X Y : Pro.{w, t} C} (a : Y.I ⥤ X.I)
    (φ : a ⋙ X.diagram ⟶ Y.diagram) {K : Type w} [Category.{t} K] [IsCofiltered K]
    (b : K ⥤ Y.I) [b.Initial] [ha : (b ⋙ a).Initial] (h : ∀ k, IsIso (φ.app (b.obj k))) :
    IsIso (strict a φ : X ⟶ Y) := by
  have e : (strict a φ : X ⟶ Y) ≫ (Y.reindexHom b : Y ⟶ Y.reindex b) =
      (strict (b ⋙ a) (Functor.whiskerLeft b φ) : X ⟶ Y.reindex b) := by
    refine hom_ext fun k ↦ ?_
    change X.stage _ (φ.app (b.obj k) ≫ 𝟙 _) = X.stage _ (φ.app (b.obj k))
    rw [Category.comp_id]
  have : IsIso ((strict a φ : X ⟶ Y) ≫ (Y.reindexHom b : Y ⟶ Y.reindex b)) := by
    rw [e]
    exact @isIso_strict _ _ X (Y.reindex b) (b ⋙ a) ha (Functor.whiskerLeft b φ) h
  exact IsIso.of_isIso_comp_right _ (Y.reindexHom b : Y ⟶ Y.reindex b)

namespace Tower

variable {J K : Type} [SmallCategory J] [SmallCategory K] [IsCofiltered J] [IsCofiltered K]

/-- The extension of a constant tower is the original levelwise functor. -/
def constantIso (F : C ⥤ D) (J : Type) [SmallCategory J] [IsCofiltered J] :
    Pro.map.{w, t} F ≅ extend (F ⋙ Functor.const J) := by
  let e (X : Pro.{w, t} C) : (CategoryTheory.Prod.snd J X.I) ⋙ X.diagram ⋙ F ≅
      (obj (F ⋙ Functor.const J) X).diagram :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
      intro i j a
      change F.map (X.diagram.map a.2) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ F.map (X.diagram.map a.2)
      rw [Category.id_comp, Category.id_comp, Category.comp_id])
  let d (X : Pro.{w, t} C) :=
    @reindexIso _ _ (Pro.mapObj F X) (J × X.I) _ _ (CategoryTheory.Prod.snd J X.I)
      (IsFiltered.initial_snd (C := J) (D := X.I))
  refine NatIso.ofComponents (fun X ↦ d X ≪≫ ofIso (e X)) ?_
  intro X Y f
  refine hom_ext fun ⟨j, i⟩ ↦ ?_
  change (mapObj F X).post (𝟙 _ ≫ 𝟙 _) (mapTo F X (f.app i)) =
    (d X ≪≫ ofIso (e X)).hom.pull
      (applyTo (F ⋙ Functor.const J) X j (f.app i))
  obtain ⟨k, a, ha⟩ := Hom.exists_stage f i
  rw [← ha]
  apply congrArg ((mapObj F X).stage k)
  change F.map a ≫ 𝟙 _ ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _) ≫ F.map a
  rw [Category.id_comp, Category.id_comp, Category.comp_id, Category.id_comp]

variable {F G : C ⥤ J ⥤ D}

/-- A transformation invertible on an initial subsystem induces a natural
isomorphism on extended towers. -/
theorem isIso_transform (α : F ⟶ G) (a : K ⥤ J) [a.Initial]
    (h : ∀ X k, IsIso ((α.app X).app (a.obj k))) :
    IsIso (transform.{w, t} α) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  let b := a.prod (𝟭 X.I)
  exact @isIso_strict_of_initial _ _ (obj F X) (obj G X) (𝟭 _) ((diagrams X).map α)
    (K × X.I) _ _ b (inferInstanceAs (a.prod (𝟭 X.I)).Initial)
      (Functor.initial_comp (a.prod (𝟭 X.I)) (𝟭 (J × X.I)))
      (fun k ↦ h (X.diagram.obj k.2) k.1)

/-- The map to an extended tower supplied by a natural cone. -/
def coneMap {H : C ⥤ D} (α : H ⋙ Functor.const J ⟶ G) :
    Pro.map.{w, t} H ⟶ extend G :=
  (constantIso H J).hom ≫ transform α

/-- A cone which is a levelwise isomorphism on an initial subsystem gives
a natural isomorphism on pro-objects. -/
theorem isIso_coneMap {H : C ⥤ D} (α : H ⋙ Functor.const J ⟶ G)
    (a : K ⥤ J) [a.Initial] (h : ∀ X k, IsIso ((α.app X).app (a.obj k))) :
    IsIso (coneMap.{w, t} α) := by
  have := isIso_transform.{w, t} α a h
  unfold coneMap
  infer_instance

/-- Restrict a tower indexed by the opposite natural numbers to a tail. -/
def tail (n : ℕ) : ℕᵒᵖ ⥤ ℕᵒᵖ where
  obj j := op (j.unop + n)
  map f := (homOfLE (Nat.add_le_add_right f.unop.le n)).op

instance (n : ℕ) : (tail n).Initial :=
  Functor.initial_of_exists_of_isCofiltered _ (fun j ↦
    ⟨j, ⟨(homOfLE (Nat.le_add_right j.unop n)).op⟩⟩)
    (fun {_ j} _ _ ↦ ⟨j, 𝟙 j, Subsingleton.elim _ _⟩)

end Tower

end EtaleHomotopy.Pro
