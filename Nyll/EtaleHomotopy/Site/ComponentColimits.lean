/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Colimits over categories with labeled components

A label constant along each morphism partitions a category into
disjoint full subcategories. Its colimit is naturally the coproduct of
the colimits over the parts. The relevant labels for the simplicial
étale site are the simplex maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

namespace EtaleHomotopy

/-- A labeling of the objects of a category that is constant along arrows. -/
structure Labeling (J : Type u) [Category.{v} J] (I : Type w) where
  /-- The label of an object. -/
  label : J → I
  /-- An arrow may only connect objects of the same label. -/
  invariant : ∀ {j k : J}, (j ⟶ k) → label j = label k

namespace Labeling

noncomputable section

variable {J : Type u} [Category.{v} J] {I : Type w} (d : Labeling J I)
  {C : Type*} [Category* C] [HasColimitsOfSize.{v, u} C] [HasCoproductsOfShape I C]
  (F : J ⥤ C)

/-- The subcategory with specified label. -/
abbrev part (i : I) : ObjectProperty J := fun j ↦ d.label j = i

/-- The colimit over each part. -/
abbrev component (i : I) : C := colimit ((d.part i).ι ⋙ F)

/-- Inclusion from an object of the diagram to the sum of the partial colimits. -/
def ι (j : J) : F.obj j ⟶ ∐ d.component F :=
  colimit.ι ((d.part (d.label j)).ι ⋙ F) ⟨j, rfl⟩ ≫ Sigma.ι (d.component F) (d.label j)

theorem ι_eq (j : J) {i : I} (h : d.label j = i) :
    d.ι F j = colimit.ι ((d.part i).ι ⋙ F) ⟨j, h⟩ ≫ Sigma.ι (d.component F) i := by
  subst i
  rfl

/-- The canonical cocone with point the sum of the partial colimits. -/
abbrev cocone : Cocone F where
  pt := ∐ d.component F
  ι :=
    { app := d.ι F
      naturality := by
        intro j k f
        change F.map f ≫ d.ι F k = d.ι F j ≫ 𝟙 _
        rw [Category.comp_id, d.ι_eq F j (d.invariant f),
          d.ι_eq F k rfl]
        let g : (⟨j, d.invariant f⟩ : (d.part (d.label k)).FullSubcategory) ⟶
            ⟨k, rfl⟩ := ObjectProperty.homMk f
        exact colimit.w_assoc ((d.part (d.label k)).ι ⋙ F) g
          (Sigma.ι (d.component F) (d.label k)) }

/-- Decomposition of the colimit as a coproduct, indexed by labels. -/
def iso : colimit F ≅ ∐ d.component F where
  hom := colimit.desc F (d.cocone F)
  inv := Sigma.desc fun i ↦ colimit.pre F (d.part i).ι
  hom_inv_id := by
    apply colimit.hom_ext
    intro j
    rw [colimit.ι_desc_assoc, Category.comp_id]
    change d.ι F j ≫ _ = _
    rw [d.ι_eq F j rfl, Category.assoc, Sigma.ι_comp_desc, colimit.ι_pre]
    rfl
  inv_hom_id := by
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_comp_desc_assoc, Category.comp_id]
    apply colimit.hom_ext
    intro j
    rw [colimit.ι_pre_assoc, colimit.ι_desc]
    exact d.ι_eq F j.obj j.property

/-- The decomposition of the colimit is natural in the diagram. -/
theorem iso_naturality {G : J ⥤ C} (f : F ⟶ G) :
    colimMap f ≫ (d.iso G).hom = (d.iso F).hom ≫
      Limits.Sigma.map (fun i ↦ colimMap (Functor.whiskerLeft (d.part i).ι f)) := by
  apply colimit.hom_ext
  intro j
  rw [ι_colimMap_assoc]
  change _ ≫ _ ≫ colimit.desc _ _ = _ ≫ colimit.desc _ _ ≫ _
  rw [colimit.ι_desc, colimit.ι_desc_assoc]
  change _ ≫ d.ι G j = d.ι F j ≫ _
  rw [d.ι_eq F j rfl, d.ι_eq G j rfl, Category.assoc, Sigma.ι_map, ι_colimMap_assoc]
  rfl

end

end Labeling

end EtaleHomotopy
