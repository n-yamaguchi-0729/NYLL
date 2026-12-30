/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RowComparison
public import Nyll.EtaleHomotopy.Descent.DiagonalZero
public import Nyll.EtaleHomotopy.Descent.EtaleComposition
public import Nyll.EtaleHomotopy.Site.Whole

/-!
# A hypercover as a bisimplicial diagram in the simplicial étale site

The two directions are the simplicial index of the base and the resolution
index. Restriction to the diagonal is the diagram of whole levels of the
diagonal scheme, regarded as étale opens by its augmentation.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.SimplicialHypercover

open EtaleOpen Bisimplicial

variable {X : SimplicialObject Scheme.{u}} (U : SimplicialHypercover X)

/-- The augmentation of the diagonal is étale at each level. -/
instance etale_augmentation_app (s : SimplexCategoryᵒᵖ) : Etale (U.augmentation.app s) :=
  (U.row s).etale s.unop.len trivial

/-- The two-variable diagram of opens associated to a simplicial hypercover. -/
def biOpens : SimplicialObject (SimplicialObject (EtaleOpen X)) where
  obj s := (U.row s).levels ⋙ levelInclusion X s
  map {s t} a :=
    { app n := ⟨a, (U.map a).app n.unop.len trivial, (U.map a).w n.unop.len trivial⟩
      naturality := fun _ _ b ↦ EtaleOpen.hom_ext
        ((Category.id_comp a).trans (Category.comp_id a).symm)
        ((U.map a).naturality b.unop trivial trivial) }
  map_id s := by
    apply NatTrans.ext
    funext n
    exact EtaleOpen.hom_ext rfl (U.map_id s n.unop.len)
  map_comp a b := by
    apply NatTrans.ext
    funext n
    exact EtaleOpen.hom_ext rfl (U.map_comp a b n.unop.len)

/-- The whole base, constant in the resolution direction. -/
abbrev biBase (X : SimplicialObject Scheme.{u}) :
    SimplicialObject (SimplicialObject (EtaleOpen X)) :=
  whole X ⋙ SimplicialObject.const _

/-- The augmentation at all bidegrees. -/
def biAugmentation : U.biOpens ⟶ biBase X where
  app s := Functor.whiskerRight
    (show (U.row s).levels ⟶ (SimplicialObject.const _).obj (Scheme.Etale.mk (𝟙 (X.obj s))) from
      { app n := (isTerminalIdentity (X.obj s)).from _
        naturality := fun _ _ _ ↦ (isTerminalIdentity (X.obj s)).hom_ext _ _ })
    (levelInclusion X s)
  naturality {s t} a := by
    apply NatTrans.ext
    funext n
    exact EtaleOpen.hom_ext ((Category.comp_id a).trans (Category.id_comp a).symm)
      ((U.map a).w n.unop.len trivial)

/-- The diagonal diagram is the diagram of whole opens over the diagonal scheme. -/
def diagOpensIso :
    (Bisimplicial.diag _).obj U.biOpens ≅ whole U.diagonal ⋙ siteCompose U.augmentation :=
  NatIso.ofComponents (fun s ↦
    { hom := ⟨𝟙 _, 𝟙 _, by
        change 𝟙 _ ≫ 𝟙 _ ≫ U.augmentation.app s = U.augmentation.app s ≫ X.map (𝟙 s)
        rw [X.map_id, Category.id_comp, Category.id_comp, Category.comp_id]⟩
      inv := ⟨𝟙 _, 𝟙 _, by
        change 𝟙 _ ≫ U.augmentation.app s = (𝟙 _ ≫ U.augmentation.app s) ≫ X.map (𝟙 s)
        rw [X.map_id, Category.comp_id]⟩
      hom_inv_id := EtaleOpen.hom_ext (Category.id_comp _) (Category.id_comp _)
      inv_hom_id := EtaleOpen.hom_ext (Category.id_comp _) (Category.id_comp _) }) (by
        intro s t a
        refine EtaleOpen.hom_ext ?_ ?_
        · change (a ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _ ≫ a
          rw [Category.comp_id, Category.comp_id, Category.id_comp]
        · change U.diagonal.map a ≫ 𝟙 _ = 𝟙 _ ≫ U.diagonal.map a
          rw [Category.comp_id, Category.id_comp])

end EtaleHomotopy.SimplicialHypercover
