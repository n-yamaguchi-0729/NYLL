/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Simplicial.Basic

/-!
# The adjunction for connected components

The functor of connected components is left adjoint to the constant
simplicial set functor. We give the maps directly in terms of the
vertices and edges of each simplex.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X Y : SSet.{u}} {n m : SimplexCategory}

/-- The vertex indexed by `i` of a simplex. -/
def vertexAt (x : X.obj (op n)) (i : Fin (n.len + 1)) : X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ n i).op x

/-- Restriction of a simplex selects the corresponding vertices. -/
theorem vertexAt_map (x : X.obj (op n)) (a : m ⟶ n) (i : Fin (m.len + 1)) :
    vertexAt (X.map a.op x) i = vertexAt x (SimplexCategory.Hom.toOrderHom a i) := by
  unfold vertexAt
  rw [← SimplexCategory.const_comp, op_comp, X.map_comp]
  rfl

/-- The unique vertex of a vertex is that vertex. -/
theorem vertexAt_zero (x : X _⦋0⦌) : vertexAt x 0 = x := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  unfold vertexAt
  rw [h, op_id, X.map_id]
  rfl

/-- All vertices of a simplex determine the same component. -/
theorem π₀_vertexAt (x : X.obj (op n)) (i : Fin (n.len + 1)) :
    SSet.π₀.mk (vertexAt x 0) = SSet.π₀.mk (vertexAt x i) := by
  let a : ⦋1⦌ ⟶ n := SimplexCategory.mkOfLe 0 i (Fin.zero_le i)
  let y := X.map a.op x
  refine SSet.π₀.sound (SSet.Edge.mk y ?_ ?_)
  · have h : SimplexCategory.δ (1 : Fin 2) ≫ a = SimplexCategory.const ⦋0⦌ n 0 := by
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ ?_))
      rw [Fin.eq_zero j]
      rfl
    unfold vertexAt
    rw [← h, op_comp, X.map_comp]
    rfl
  · have h : SimplexCategory.δ (0 : Fin 2) ≫ a = SimplexCategory.const ⦋0⦌ n i := by
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ ?_))
      rw [Fin.eq_zero j]
      rfl
    unfold vertexAt
    rw [← h, op_comp, X.map_comp]
    rfl

/-- Maps from the set of components are the same as simplicial maps
to a constant simplicial set. -/
def π₀ConstEquiv (X : SSet.{u}) (T : Type u) :
    (X.π₀ ⟶ T) ≃ (X ⟶ (Functor.const SimplexCategoryᵒᵖ).obj T) where
  toFun f :=
    { app := fun _ ↦ TypeCat.ofHom fun x ↦ f (SSet.π₀.mk (vertexAt x 0))
      naturality := fun {_ _} a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        change f (SSet.π₀.mk (vertexAt (X.map a x) 0)) = f (SSet.π₀.mk (vertexAt x 0))
        erw [vertexAt_map x a.unop]
        exact congrArg f (π₀_vertexAt x _).symm }
  invFun g := TypeCat.ofHom (SSet.π₀.lift (g.app _) fun x y e ↦ by
    conv_lhs => rw [← e.src_eq]
    conv_rhs => rw [← e.tgt_eq]
    exact (g.naturality_apply (SimplexCategory.δ (1 : Fin 2)).op e.edge).trans
      (g.naturality_apply (SimplexCategory.δ (0 : Fin 2)).op e.edge).symm)
  left_inv f := by
    refine ConcreteCategory.hom_ext _ _ fun c ↦ ?_
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
    exact congrArg (fun y ↦ f (SSet.π₀.mk y)) (vertexAt_zero x)
  right_inv g := by
    refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact g.naturality_apply (SimplexCategory.const ⦋0⦌ n.unop 0).op x

/-- The adjunction between connected components and constant simplicial sets. -/
def π₀ConstAdjunction : SSet.π₀Functor.{u} ⊣ Functor.const SimplexCategoryᵒᵖ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := π₀ConstEquiv
      homEquiv_naturality_left_symm := fun {_ _ _} _ _ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun c ↦ ?_
        obtain ⟨_, rfl⟩ := SSet.π₀.mk_surjective c
        rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

end EtaleHomotopy
