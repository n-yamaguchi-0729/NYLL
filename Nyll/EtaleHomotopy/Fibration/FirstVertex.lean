/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.FaceData
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Vertex

/-!
# First-vertex transport on simplicial schemes

Each simplicial operator singles out an edge from the first vertex
of a simplex to the first vertex of the restricted simplex. A pair
of operators determines a two-simplex witnessing composition.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PrincipalDescent

open SimplexCategory

variable {l m n : SimplexCategoryᵒᵖ}

/-- The initial vertex of a simplex. -/
def first (n : SimplexCategoryᵒᵖ) : n ⟶ op ⦋0⦌ := (const ⦋0⦌ n.unop 0).op

theorem first_zero : first (op ⦋0⦌) = 𝟙 _ := Subsingleton.elim _ _

theorem first_one : first (op ⦋1⦌) = (δ 1).op := congrArg Quiver.Hom.op δ_one_eq_const.symm

/-- The edge comparing the first vertices before and after restriction. -/
def path (f : m ⟶ n) : m ⟶ op ⦋1⦌ :=
  (LocalSystem.initialEdge ((first n).unop ≫ f.unop)).op

theorem path_src (f : m ⟶ n) : path f ≫ (δ 1).op = first m :=
  congrArg Quiver.Hom.op (LocalSystem.initialEdge_src _)

theorem path_tgt (f : m ⟶ n) : path f ≫ (δ 0).op = f ≫ first n :=
  congrArg Quiver.Hom.op (LocalSystem.initialEdge_tgt _)

theorem path_zero : path (δ (0 : Fin 2)).op = 𝟙 _ :=
  Quiver.Hom.unop_inj (Hom.ext_one_left _ _)

theorem path_first (m : SimplexCategoryᵒᵖ) : path (first m) = path (𝟙 m) :=
  Quiver.Hom.unop_inj (Hom.ext_one_left _ _)

/-- The comparison triangle for a pair of composable simplicial operators. -/
def triangle (f : l ⟶ m) (g : m ⟶ n) : l ⟶ op ⦋2⦌ :=
  (mkOfLeComp 0 _ _ (Fin.zero_le _)
    (f.unop.toOrderHom.monotone (Fin.zero_le (g.unop.toOrderHom 0)))).op

theorem triangle_two (f : l ⟶ m) (g : m ⟶ n) : triangle f g ≫ (δ 2).op = path f :=
  Quiver.Hom.unop_inj (Hom.ext_one_left _ _)

theorem triangle_zero (f : l ⟶ m) (g : m ⟶ n) :
    triangle f g ≫ (δ 0).op = f ≫ path g :=
  Quiver.Hom.unop_inj (Hom.ext_one_left _ _)

theorem triangle_one (f : l ⟶ m) (g : m ⟶ n) : triangle f g ≫ (δ 1).op = path (f ≫ g) :=
  Quiver.Hom.unop_inj (Hom.ext_one_left _ _)

variable {X : SimplicialObject Scheme.{u}} {G : Type u} [Group G] {T : Scheme.{u}}

@[reassoc]
theorem map_path_src (X : SimplicialObject Scheme.{u}) (f : m ⟶ n) :
    X.map (path f) ≫ X.δ 1 = X.map (first m) := by
  rw [SimplicialObject.δ, ← X.map_comp, path_src]

@[reassoc]
theorem map_path_tgt (X : SimplicialObject Scheme.{u}) (f : m ⟶ n) :
    X.map (path f) ≫ X.δ 0 = X.map f ≫ X.map (first n) := by
  rw [SimplicialObject.δ, ← X.map_comp, path_tgt, X.map_comp]

variable (D : PrincipalDescent G X)

/-- Transport along the path of a composite agrees with successive transport. -/
theorem rel_comp {x : T ⟶ X.obj l} (f : l ⟶ m) (g : m ⟶ n) {s t r : T ⟶ D.Y}
    (h : D.Rel (x ≫ X.map (path f)) s t)
    (k : D.Rel ((x ≫ X.map f) ≫ X.map (path g)) t r) :
    D.Rel (x ≫ X.map (path (f ≫ g))) s r := by
  have eq (i : Fin 3) : (x ≫ X.map (triangle f g)) ≫ X.δ i =
      x ≫ X.map (triangle f g ≫ (δ i).op) := by
    rw [Category.assoc, X.map_comp]
    rfl
  rw [← triangle_one f g, ← eq]
  apply D.cocycle _ (t := t)
  · rw [eq, triangle_two]
    exact h
  · rw [eq, triangle_zero, X.map_comp, ← Category.assoc]
    exact k

theorem path_exists_tgt (f : m ⟶ n) {x : T ⟶ X.obj m} {s : T ⟶ D.Y}
    (h : x ≫ X.map (first m) = s ≫ D.p) :
    ∃ t, D.Rel (x ≫ X.map (path f)) s t := by
  apply D.exists_tgt
  rw [Category.assoc, map_path_src, h]

theorem path_exists_src (f : m ⟶ n) {x : T ⟶ X.obj m} {t : T ⟶ D.Y}
    (h : (x ≫ X.map f) ≫ X.map (first n) = t ≫ D.p) :
    ∃ s, D.Rel (x ≫ X.map (path f)) s t := by
  apply D.exists_src
  rw [Category.assoc, map_path_tgt, ← Category.assoc, h]

/-- The cocycle forces identity transport along a degenerate first edge. -/
theorem rel_id {x : T ⟶ X.obj m} {s : T ⟶ D.Y} (h : x ≫ X.map (first m) = s ≫ D.p) :
    D.Rel (x ≫ X.map (path (𝟙 m))) s s := by
  obtain ⟨t, ht⟩ := D.path_exists_tgt (𝟙 m) h
  obtain ⟨r, hr⟩ := D.path_exists_src (𝟙 m) (x := x) (t := s)
    (by rw [X.map_id, Category.comp_id, h])
  have hh := D.rel_comp (𝟙 m) (𝟙 m) hr (t := s) (r := t)
    (by rw [X.map_id, Category.comp_id]; exact ht)
  rw [Category.id_comp] at hh
  rw [hh.unique_src ht] at hr
  exact hr

end EtaleHomotopy.PrincipalDescent
