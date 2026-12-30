/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.Category

/-!
# Whole levels of the diagram as étale opens

The identity étale opens form a diagram of the étale category.
The associated inclusion of the indexing category is right
adjoint to projection onto the index.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {J : Type} [SmallCategory J]

open Opposite
open scoped Simplicial

namespace EtaleOpen

/-- The identity étale opens and their structure maps. -/
abbrev whole (X : J ⥤ Scheme.{u}) : J ⥤ EtaleOpen X where
  obj n := ⟨n, Scheme.Etale.mk (𝟙 (X.obj n))⟩
  map f := ⟨f, X.map f, by
    change X.map f ≫ 𝟙 _ = 𝟙 _ ≫ X.map f
    rw [Category.id_comp, Category.comp_id]⟩
  map_id n := hom_ext rfl (X.map_id n)
  map_comp f g := hom_ext rfl (X.map_comp f g)

variable {X : J ⥤ Scheme.{u}} {U V : EtaleOpen X} {n m : J}

/-- The canonical map to the whole scheme at another level. -/
def toWhole (U : EtaleOpen X) (i : U.level ⟶ n) : U ⟶ (whole X).obj n :=
  ⟨i, U.hom ≫ X.map i, Category.comp_id _⟩

@[simp] theorem toWhole_base (i : U.level ⟶ n) : (U.toWhole i).base = i := rfl

@[simp] theorem toWhole_left (i : U.level ⟶ n) :
    (U.toWhole i).left = U.hom ≫ X.map i := rfl

/-- The index map determines any map to a whole level. -/
theorem toWhole_eq (f : U ⟶ (whole X).obj n) : U.toWhole f.base = f := by
  refine hom_ext rfl ?_
  exact f.w.symm.trans (Category.comp_id _)

@[reassoc] theorem comp_toWhole (f : V ⟶ U) (i : U.level ⟶ n) :
    f ≫ U.toWhole i = V.toWhole (f.base ≫ i) :=
  (toWhole_eq _).symm

@[reassoc] theorem toWhole_map (i : U.level ⟶ n) (j : n ⟶ m) :
    U.toWhole i ≫ (whole X).map j = U.toWhole (i ≫ j) :=
  (toWhole_eq _).symm

/-- The functor of whole levels is right adjoint to projection. -/
def projectionAdjunction (X : J ⥤ Scheme.{u}) : projection X ⊣ whole X :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun U _ ↦
        { toFun := fun i ↦ U.toWhole i
          invFun := fun f ↦ f.base
          left_inv := fun _ ↦ rfl
          right_inv := fun f ↦ toWhole_eq f }
      homEquiv_naturality_left_symm := fun _ _ ↦ rfl
      homEquiv_naturality_right := fun _ _ ↦ (toWhole_map _ _).symm }

instance (X : J ⥤ Scheme.{u}) : (whole X).IsRightAdjoint :=
  (projectionAdjunction X).isRightAdjoint

/-- A face of the whole one-simplex as a morphism of étale opens. -/
abbrev face (X : SimplicialObject Scheme.{u}) (i : Fin 2) :
    (whole X).obj (op ⦋1⦌) ⟶ (whole X).obj (op ⦋0⦌) :=
  (whole X).map (SimplexCategory.δ i).op

end EtaleOpen

end EtaleHomotopy
