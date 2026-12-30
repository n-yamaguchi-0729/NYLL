/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public import StacksFrontier.AlgebraicTopology.Decalage

/-!
# Diagonals of bisimplicial objects and homotopies

A homotopy in the outer direction induces a homotopy on the diagonal
by using the matching degeneracy in the inner direction. In particular
the diagonal of the outer décalage retracts onto the zeroth row.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped Simplicial

universe v u

namespace EtaleHomotopy.Bisimplicial

variable (C : Type u) [Category.{v} C]

/-- Restrict a bisimplicial diagram to the diagonal. -/
abbrev diag : SimplicialObject (SimplicialObject C) ⥤ SimplicialObject C :=
  Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj (Functor.diag _)

variable {C} {A B D : SimplicialObject C}
  {s t r : SimplexCategoryᵒᵖ}

/-- Apply a simplicial map and an operator simultaneously. -/
def pair (α : A ⟶ B) (f : s ⟶ t) : A.obj s ⟶ B.obj t :=
  α.app s ≫ B.map f

theorem pair_comp (α : A ⟶ B) (β : B ⟶ D) (f : s ⟶ t) (g : t ⟶ r) :
    pair α f ≫ pair β g = pair (α ≫ β) (f ≫ g) := by
  unfold pair
  rw [NatTrans.comp_app, D.map_comp, Category.assoc, Category.assoc,
    β.naturality_assoc]

theorem pair_id (α : A ⟶ B) (s : SimplexCategoryᵒᵖ) :
    pair α (𝟙 s) = α.app s := by rw [pair, B.map_id, Category.comp_id]

variable {X Y : SimplicialObject (SimplicialObject C)} {f g : X ⟶ Y}

theorem diag_δ (X : SimplicialObject (SimplicialObject C)) {n : ℕ} (i : Fin (n + 2)) :
    ((diag C).obj X).δ i = pair (X.δ i) (SimplexCategory.δ i).op := rfl

theorem diag_σ (X : SimplicialObject (SimplicialObject C)) {n : ℕ} (i : Fin (n + 1)) :
    ((diag C).obj X).σ i = pair (X.σ i) (SimplexCategory.σ i).op := rfl

/-- Applying the diagonal to a simplicial homotopy in the outer direction. -/
def diagHomotopy (H : SimplicialObject.Homotopy f g) :
    SimplicialObject.Homotopy ((diag C).map f) ((diag C).map g) where
  h i := by
    let t := pair (H.h i) (SimplexCategory.σ i).op
    exact t
  h_zero_comp_δ_zero n := by
    rw [diag_δ, pair_comp, H.h_zero_comp_δ_zero, ← op_comp,
      SimplexCategory.δ_comp_σ_self' (by rfl), op_id, pair_id]
    rfl
  h_last_comp_δ_last n := by
    rw [diag_δ, pair_comp, H.h_last_comp_δ_last, ← op_comp,
      SimplexCategory.δ_comp_σ_succ' (by rfl), op_id, pair_id]
    rfl
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    rw [diag_δ, diag_δ, pair_comp, pair_comp, H.h_succ_comp_δ_castSucc_of_lt i j hij,
      ← op_comp, ← op_comp, SimplexCategory.δ_comp_σ_of_le hij]
  h_succ_comp_δ_castSucc_succ j := by
    rw [diag_δ, pair_comp, pair_comp, H.h_succ_comp_δ_castSucc_succ,
      ← op_comp, ← op_comp, SimplexCategory.δ_comp_σ_succ,
      SimplexCategory.δ_comp_σ_self' (by rfl)]
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    rw [diag_δ, diag_δ, pair_comp, pair_comp, H.h_castSucc_comp_δ_succ_of_lt i j hji,
      ← op_comp, ← op_comp, SimplexCategory.δ_comp_σ_of_gt hji]
  h_comp_σ_castSucc_of_le i j hij := by
    rw [diag_σ, diag_σ, pair_comp, pair_comp, H.h_comp_σ_castSucc_of_le i j hij,
      ← op_comp, ← op_comp, SimplexCategory.σ_comp_σ hij]
  h_comp_σ_succ_of_lt i j hji := by
    rw [diag_σ, diag_σ, pair_comp, pair_comp, H.h_comp_σ_succ_of_lt i j hji,
      ← op_comp, ← op_comp, SimplexCategory.σ_comp_σ hji]

open SimplicialObject

variable [Preadditive C]

/-- Diagonal chains of the outer décalage retract onto the chains
of the zeroth row. -/
def decEquiv (X : SimplicialObject (SimplicialObject C)) :
    HomotopyEquiv ((alternatingFaceMapComplex C).obj ((diag C).obj (dec X)))
      ((alternatingFaceMapComplex C).obj (X _⦋0⦌)) := by
  let e := decExtraDegeneracy X
  let F := diag C ⋙ alternatingFaceMapComplex C
  let Y := (SimplicialObject.const (SimplicialObject C)).obj (X _⦋0⦌)
  let i : (diag C).obj Y ≅ X _⦋0⦌ := NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro s t a
    change (𝟙 _ ≫ (X _⦋0⦌).map a) ≫ 𝟙 _ = 𝟙 _ ≫ (X _⦋0⦌).map a
    rw [Category.comp_id])
  let a : dec X ⟶ Y := decAug X
  let b : Y ⟶ dec X := e.section_
  have h : SimplicialObject.Homotopy (a ≫ b) (𝟙 (dec X)) := e.homotopy
  let t : HomotopyEquiv (F.obj (dec X)) (F.obj Y) :=
    ⟨F.map a, F.map b, by
      rw [← F.map_comp, ← F.map_id (dec X)]
      exact (diagHomotopy h).toChainHomotopy, by
      exact Homotopy.ofEq (by rw [← F.map_comp, show b ≫ a = 𝟙 Y from e.section_comp_hom,
        F.map_id])⟩
  exact t.trans (HomotopyEquiv.ofIso ((alternatingFaceMapComplex C).mapIso i))

end EtaleHomotopy.Bisimplicial
