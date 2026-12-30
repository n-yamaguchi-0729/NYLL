/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Detection
public import Nyll.EtaleHomotopy.Pro.Projection
public import Nyll.EtaleHomotopy.Pro.Strict

/-!
# Maps to constant pro-objects from compatible systems of maps

A cocone on the presenting diagram yields a morphism to the constant system.
If each leg is an isomorphism, so is that morphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u v w t

namespace EtaleHomotopy

namespace Pro

variable {C : Type u} [Category.{v} C] {X Y : Pro.{w, t} C} {S T : C}

/-- All the legs of a cocone represent the same morphism to a fixed target. -/
theorem stage_eq_of_cocone (a : X.diagram ⟶ (Functor.const _).obj T) (i j : X.I) :
    X.stage i (a.app i) = X.stage j (a.app j) := by
  obtain ⟨k, f, g, _⟩ := IsCofilteredOrEmpty.cone_objs i j
  refine X.stage_eq_iff.mpr ⟨k, f, g, ?_⟩
  rw [a.naturality, a.naturality]
  rfl

/-- Map of inverse systems represented by the legs of a cocone. -/
def coconeMap (a : X.diagram ⟶ (Functor.const _).obj T) : X ⟶ (const C).obj T :=
  let i := Classical.choice (IsCofiltered.nonempty (C := X.I))
  (toConstEquiv X T).symm (X.stage i (a.app i))

theorem toConstEquiv_coconeMap (a : X.diagram ⟶ (Functor.const _).obj T) (i : X.I) :
    toConstEquiv X T (coconeMap (X := X) a) = X.stage i (a.app i) :=
  stage_eq_of_cocone (X := X) a _ _

/-- A compatible family of isomorphisms trivializes an inverse system. -/
theorem isIso_coconeMap (a : X.diagram ⟶ (Functor.const _).obj T) [∀ i, IsIso (a.app i)] :
    IsIso (coconeMap (X := X) a) := by
  rw [← (toConstEquiv X T).symm_apply_apply (coconeMap a), isIso_toConst_iff_post]
  intro S
  constructor
  · intro f g h
    let i := Classical.choice (IsCofiltered.nonempty (C := X.I))
    change X.post f _ = X.post g _ at h
    rw [toConstEquiv_coconeMap a i, post_stage, post_stage] at h
    obtain ⟨j, k, hk⟩ := X.stage_eq_iff_same.mp h
    have he : X.diagram.map k ≫ a.app i = a.app j :=
      (a.naturality k).trans (Category.comp_id _)
    rw [← Category.assoc, he, ← Category.assoc, he] at hk
    exact (cancel_epi (a.app j)).mp hk
  · intro z
    obtain ⟨i, f, rfl⟩ := X.exists_stage z
    refine ⟨inv (a.app i) ≫ f, ?_⟩
    change X.post _ _ = _
    rw [toConstEquiv_coconeMap a i, post_stage, IsIso.hom_inv_id_assoc]

/-- A strict map compatible with the cocone legs commutes with the associated maps
to constant pro-objects. -/
theorem strict_coconeMap (a : X.diagram ⟶ (Functor.const _).obj S)
    (b : Y.diagram ⟶ (Functor.const _).obj T) (F : Y.I ⥤ X.I)
    (φ : F ⋙ X.diagram ⟶ Y.diagram) (f : S ⟶ T)
    (h : ∀ j, φ.app j ≫ b.app j = a.app (F.obj j) ≫ f) :
    (strict F φ : X ⟶ Y) ≫ coconeMap (X := Y) b =
      coconeMap (X := X) a ≫ (const C).map f := by
  let j := Classical.choice (IsCofiltered.nonempty (C := Y.I))
  apply (toConstEquiv X T).injective
  rw [toConstEquiv_comp, toConstEquiv_comp_const, toConstEquiv_coconeMap b j,
    toConstEquiv_coconeMap a (F.obj j), Hom.pull_stage, strict_app, post_stage, post_stage, h]

end Pro

end EtaleHomotopy
