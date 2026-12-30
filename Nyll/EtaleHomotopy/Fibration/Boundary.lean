/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Edges

/-!
# Lifting edges and triangles in an étale hypercover

The matching conditions in the first two positive degrees imply
étale-local lifting for any pair of vertices over the same point
and any three edges with the same endpoints in pairs. All points
are generalized scheme-valued points.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Hypercover

open SimplexCategory

variable {S T : Scheme.{u}} (U : Hypercover S)

/-- In degree one a prescribed pair of endpoints lifts after étale base change. -/
theorem lift_edge (x y : T ⟶ U.simplicial _⦋0⦌) (h : x ≫ U.π 0 trivial = y ≫ U.π 0 trivial) :
    ∃ (Z : Scheme.{u}) (f : Z ⟶ T) (_ : Etale f) (_ : Surjective f)
      (e : Z ⟶ U.simplicial _⦋1⦌), e ≫ U.simplicial.δ 1 = f ≫ x ∧ e ≫ U.simplicial.δ 0 = f ≫ y := by
  let p := (U.prior 1 trivial).isPullback_matchingOne
  let b := p.lift x y h
  have := U.surjective 1
  refine ⟨_, pullback.fst b (U.comparison 1 trivial), inferInstance, inferInstance,
    pullback.snd _ _, ?_, ?_⟩
  · change _ ≫ U.map (δ 1) trivial trivial = _
    erw [← U.comparison_face trivial (δ (1 : Fin 2)) (by decide), ← Category.assoc,
      ← pullback.condition, Category.assoc, p.lift_fst]
    rfl
  · change _ ≫ U.map (δ 0) trivial trivial = _
    erw [← U.comparison_face trivial (δ (0 : Fin 2)) (by decide), ← Category.assoc,
      ← pullback.condition, Category.assoc, p.lift_snd]
    rfl

/-- Three edges with pairwise matching vertices in a hypercover. -/
structure Triangle (T : Scheme.{u}) where
  /-- Vertices. -/
  v : Fin 3 → (T ⟶ U.simplicial _⦋0⦌)
  /-- Faces, indexed by the omitted vertex. -/
  e : Fin 3 → (T ⟶ U.simplicial _⦋1⦌)
  /-- Initial vertices of the edges. -/
  src : ∀ i, e i ≫ U.simplicial.δ 1 = v ((δ i).toOrderHom 0)
  /-- Final vertices of the edges. -/
  tgt : ∀ i, e i ≫ U.simplicial.δ 0 = v ((δ i).toOrderHom 1)

namespace Triangle

variable {U} (A : U.Triangle T)

/-- All edges of a triangle, including the three degenerate ones. -/
def edge (a : ⦋1⦌ ⟶ ⦋2⦌) : T ⟶ U.simplicial _⦋1⦌ :=
  match a.toOrderHom 0, a.toOrderHom 1 with
  | 0, 1 => A.e 2
  | 0, 2 => A.e 1
  | 1, 2 => A.e 0
  | i, _ => A.v i ≫ U.simplicial.σ 0

theorem edge_face (i : Fin 3) : A.edge (δ i) = A.e i := by
  fin_cases i <;> rfl

theorem edge_const (i : Fin 3) :
    A.edge (const _ _ i) = A.v i ≫ U.simplicial.σ 0 := by
  fin_cases i <;> rfl

theorem edge_src (a : ⦋1⦌ ⟶ ⦋2⦌) :
    A.edge a ≫ U.simplicial.δ 1 = A.v (a.toOrderHom 0) := by
  rcases eq_of_one_to_two a with (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · rw [edge_face, A.src]
  · rw [edge_const, Category.assoc, U.simplicial.δ_comp_σ_succ'
      (show (1 : Fin 2) = (0 : Fin 1).succ by rfl), Category.comp_id]
    rfl

theorem edge_tgt (a : ⦋1⦌ ⟶ ⦋2⦌) :
    A.edge a ≫ U.simplicial.δ 0 = A.v (a.toOrderHom 1) := by
  rcases eq_of_one_to_two a with (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · rw [edge_face, A.tgt]
  · rw [edge_const, Category.assoc, U.simplicial.δ_comp_σ_self'
      (show (0 : Fin 2) = (0 : Fin 1).castSucc by rfl), Category.comp_id]
    rfl

theorem edge_vertex (a : ⦋0⦌ ⟶ ⦋1⦌) (b : ⦋1⦌ ⟶ ⦋2⦌) :
    A.edge b ≫ U.map a trivial trivial = A.v ((a ≫ b).toOrderHom 0) := by
  obtain ⟨i, rfl⟩ := exists_eq_const_of_zero a
  fin_cases i
  · erw [← δ_one_eq_const]
    exact A.edge_src b
  · erw [← δ_zero_eq_const]
    exact A.edge_tgt b

theorem edge_over (a : ⦋1⦌ ⟶ ⦋2⦌) (p : T ⟶ S)
    (h : ∀ i, A.v i ≫ U.π 0 trivial = p) : A.edge a ≫ U.π 1 trivial = p := by
  have e : U.simplicial.δ (1 : Fin 2) ≫ U.π 0 trivial = U.π 1 trivial :=
    U.map_π _ _ _
  erw [← e, ← Category.assoc, edge_src, h]

/-- The triangle defines a generalized point of the second matching scheme. -/
def boundary (p : T ⟶ S) (h : ∀ i, A.v i ≫ U.π 0 trivial = p) :
    (U.prior 2 trivial).Boundary p where
  app {m} a hm := by
    match m with
    | 0 => exact A.v (a.toOrderHom 0)
    | 1 => exact A.edge a
    | m + 2 => omega
  w {m} a hm := by
    match m with
    | 0 => exact h _
    | 1 => exact A.edge_over _ _ h
    | m + 2 => omega
  naturality {l m} a b hl hm := by
    match l, m with
    | 0, 0 =>
      rw [Subsingleton.elim a (𝟙 ⦋0⦌), Category.id_comp, EtaleDiagram.map_id, Category.comp_id]
    | 0, 1 => exact A.edge_vertex a b
    | 1, 0 =>
      have h₁ : a = σ 0 := Subsingleton.elim _ _
      have h₂ : a ≫ b = const _ _ (b.toOrderHom 0) := by
        rw [h₁]
        exact Hom.ext_one_left _ _
      change A.v _ ≫ U.map a trivial trivial = A.edge (a ≫ b)
      rw [h₂, edge_const, h₁]
      rfl
    | 1, 1 =>
      change A.edge b ≫ U.map a trivial trivial = A.edge (a ≫ b)
      rcases eq_of_one_to_one a with (⟨i, rfl⟩ | rfl)
      · let j : ⦋0⦌ ⟶ ⦋1⦌ := const _ _ i
        have h₁ : const ⦋1⦌ ⦋1⦌ i = σ 0 ≫ j := Hom.ext_one_left _ _
        have h₂ : const ⦋1⦌ ⦋1⦌ i ≫ b = const _ _ (b.toOrderHom i) := Hom.ext_one_left _ _
        erw [h₂, edge_const, h₁, U.map_comp _ _ trivial trivial trivial,
          ← Category.assoc, edge_vertex]
        rfl
      · erw [U.map_id, Category.comp_id, Category.id_comp]
    | _ + 2, _ | _, _ + 2 => omega

/-- In degree two a prescribed triangle lifts after étale base change. -/
theorem lift (p : T ⟶ S) (h : ∀ i, A.v i ≫ U.π 0 trivial = p) :
    ∃ (Z : Scheme.{u}) (f : Z ⟶ T) (_ : Etale f) (_ : Surjective f)
      (t : Z ⟶ U.simplicial _⦋2⦌), ∀ i, t ≫ U.simplicial.δ i = f ≫ A.e i := by
  let b := A.boundary p h
  have := U.surjective 2
  refine ⟨_, pullback.fst b.lift (U.comparison 2 trivial), inferInstance, inferInstance,
    pullback.snd _ _, ?_⟩
  intro i
  change _ ≫ U.map (δ i) trivial trivial = _
  erw [← U.comparison_face trivial (δ i) (by decide), ← Category.assoc,
    ← pullback.condition, Category.assoc, b.lift_face]
  exact congrArg (_ ≫ ·) (A.edge_face i)

end Triangle

end EtaleHomotopy.Hypercover
