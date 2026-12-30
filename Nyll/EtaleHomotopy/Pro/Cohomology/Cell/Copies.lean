/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Neighborhood

/-!
# Realization of a coproduct of copies

In each stage of the skeletal filtration the simplices being attached
have the same dimension. The corresponding topological coproduct
is the product of a discrete index space with a single realization.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits SSet Topology
open scoped Simplicial

universe u

namespace EtaleHomotopy.Cell

variable (I : Type u)

/-- A disjoint union of copies of a space. -/
abbrev copies (X : TopCat.{u}) := TopCat.of ((TopCat.discrete.obj I) × X)

/-- Inclusion of the copy with index `i`. -/
def copyIn (X : TopCat.{u}) (i : I) : X ⟶ copies I X :=
  TopCat.ofHom ⟨fun x ↦ (i, x), continuous_const.prodMk continuous_id⟩

/-- The product with a discrete index space is a coproduct. -/
def copiesIsColimit (X : TopCat.{u}) :
    IsColimit (Cofan.mk (copies I X) (copyIn I X)) :=
  Cofan.IsColimit.mk _
    (fun c ↦ TopCat.ofHom ⟨fun z ↦ c.inj z.1 z.2,
      continuous_prod_of_discrete_left.mpr fun i ↦ (c.inj i).hom.continuous⟩)
    (fun _ _ ↦ rfl)
    (fun _ _ h ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ConcreteCategory.congr_hom (h z.1) z.2)

/-- Apply a continuous map separately on each copy. -/
def copiesMap {X Y : TopCat.{u}} (f : X ⟶ Y) : copies I X ⟶ copies I Y :=
  TopCat.ofHom ⟨Prod.map id f, continuous_fst.prodMk (f.hom.continuous.comp continuous_snd)⟩

/-- A coproduct of copies of a simplicial set. -/
abbrev sum (A : SSet.{u}) : SSet.{u} := ∐ fun _ : I ↦ A

/-- The simplicial inclusion of one copy. -/
abbrev sumIn (A : SSet.{u}) (i : I) : A ⟶ sum I A := Sigma.ι (fun _ : I ↦ A) i

/-- Apply a simplicial map separately on each copy. -/
abbrev sumMap {A B : SSet.{u}} (f : A ⟶ B) : sum I A ⟶ sum I B :=
  Limits.Sigma.map (fun _ : I ↦ f)

/-- The realization of the simplicial coproduct is a topological coproduct. -/
def realizedIsColimit (A : SSet.{u}) :
    IsColimit (Cofan.mk |sum I A| (fun i : I ↦ SSet.toTop.map (sumIn I A i))) :=
  isColimitCofanMkObjOfIsColimit SSet.toTop (fun _ : I ↦ A) _ (coproductIsCoproduct _)

/-- The isomorphism identifying the realized coproduct with the concrete disjoint union. -/
def realizedIso (A : SSet.{u}) : |sum I A| ≅ copies I |A| :=
  (realizedIsColimit I A).coconePointUniqueUpToIso (copiesIsColimit I |A|)

/-- Each realized summand maps to the corresponding copy. -/
@[reassoc]
theorem sumIn_realizedIso (A : SSet.{u}) (i : I) :
    SSet.toTop.map (sumIn I A i) ≫ (realizedIso I A).hom = copyIn I |A| i :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (realizedIsColimit I A) (copiesIsColimit I |A|) ⟨i⟩

/-- The realization isomorphism is natural in the repeated simplicial set. -/
theorem realizedIso_naturality {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.toTop.map (sumMap I f) ≫ (realizedIso I B).hom =
      (realizedIso I A).hom ≫ copiesMap I (SSet.toTop.map f) := by
  apply (realizedIsColimit I A).hom_ext
  rintro ⟨i⟩
  change SSet.toTop.map (sumIn I A i) ≫ _ = SSet.toTop.map (sumIn I A i) ≫ _
  rw [← Category.assoc, ← SSet.toTop.map_comp, sumIn, sumMap,
    Sigma.ι_map, SSet.toTop.map_comp, Category.assoc]
  exact (congrArg (SSet.toTop.map f ≫ ·) (sumIn_realizedIso I B i)).trans
    (sumIn_realizedIso_assoc I A i (copiesMap I (SSet.toTop.map f))).symm

end EtaleHomotopy.Cell
