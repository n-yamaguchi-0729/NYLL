/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Prism.Cut
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Topology.UnitInterval

/-!
# Marginals of a probability distribution on a prism

A distribution on a product with the ordered two-element set determines
a point of the geometric prism. In the ordered triangulation the support
must form a chain in the product order.
-/

@[expose] public section

open Convexity

namespace EtaleHomotopy.Prism

variable {n : ℕ} (p : StdSimplex ℝ (Fin n × Fin 2))

/-- Weight of a base vertex after summing over the two layers. -/
theorem fst_weight (i : Fin n) :
    (p.map Prod.fst).weights i = p.weights (i, 0) + p.weights (i, 1) := by
  rw [StdSimplex.weights_map, Finsupp.mapDomain_apply, Finsupp.sum_fintype,
    Fintype.sum_prod_type]
  · simp only [Fin.sum_univ_two, Finsupp.single_apply, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · intro x
    rw [Finsupp.single_zero, zero_apply]

/-- Total mass in a layer of the prism. -/
theorem snd_weight (k : Fin 2) :
    (p.map Prod.snd).weights k = ∑ i, p.weights (i, k) := by
  rw [StdSimplex.weights_map, Finsupp.mapDomain_apply, Finsupp.sum_fintype,
    Fintype.sum_prod_type]
  · simp only [Finsupp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · intro x
    rw [Finsupp.single_zero, zero_apply]

/-- A distribution determines a pair consisting of its first marginal
and the weight of the upper layer. -/
noncomputable def coord : StdSimplex ℝ (Fin n) × unitInterval :=
  (p.map Prod.fst, ⟨(p.map Prod.snd).weights 1, StdSimplex.weights_nonneg _,
    StdSimplex.weights_apply_le_one _ _⟩)

/-- The two coordinates depend continuously on all weights. -/
theorem continuous_coord :
    Continuous (coord (n := n)) :=
  (StdSimplex.continuous_map ℝ Prod.fst).prodMk
    (((StdSimplex.continuous_weights_apply ℝ 1).comp
      (StdSimplex.continuous_map ℝ Prod.snd)).subtype_mk _)

/-- Ordered distributions are supported on a simplex of the triangulation. -/
def Ordered : Prop := IsChain (· < ·) (p.weights.support : Set (Fin n × Fin 2))

/-- A vertex of the lower layer must precede any vertex of the upper layer. -/
theorem Ordered.le {p : StdSimplex ℝ (Fin n × Fin 2)} (h : Ordered p) {i j : Fin n}
    (hi : p.weights (i, 0) ≠ 0) (hj : p.weights (j, 1) ≠ 0) : i ≤ j := by
  have hne : (i, (0 : Fin 2)) ≠ (j, 1) := fun e ↦ zero_ne_one (congrArg Prod.snd e)
  rcases h (Finsupp.mem_support_iff.mpr hi) (Finsupp.mem_support_iff.mpr hj) hne with h' | h'
  · exact (le_of_lt h').1
  · exact (show ¬ (1 : Fin 2) ≤ 0 by decide) (le_of_lt h').2 |>.elim

/-- The order between the two layers suffices for the support to be a chain. -/
theorem ordered_of_le (h : ∀ i j : Fin n, p.weights (i, 0) ≠ 0 →
    p.weights (j, 1) ≠ 0 → i ≤ j) : Ordered p := by
  rintro ⟨i, k⟩ hi ⟨j, l⟩ hj hne
  replace hi := Finsupp.mem_support_iff.mp hi
  replace hj := Finsupp.mem_support_iff.mp hj
  suffices (i, k) ≤ (j, l) ∨ (j, l) ≤ (i, k) from
    this.imp (fun h' ↦ lt_of_le_of_ne h' hne) (fun h' ↦ lt_of_le_of_ne h' hne.symm)
  have h₂ : ∀ a : Fin 2, a = 0 ∨ a = 1 := Fin.forall_fin_two.mpr ⟨Or.inl rfl, Or.inr rfl⟩
  rcases h₂ k with rfl | rfl <;> rcases h₂ l with rfl | rfl
  · exact (le_total i j).imp (fun e ↦ ⟨e, le_rfl⟩) (fun e ↦ ⟨e, le_rfl⟩)
  · exact Or.inl ⟨h i j hi hj, Fin.zero_le _⟩
  · exact Or.inr ⟨h j i hj hi, Fin.zero_le _⟩
  · exact (le_total i j).imp (fun e ↦ ⟨e, le_rfl⟩) (fun e ↦ ⟨e, le_rfl⟩)

end EtaleHomotopy.Prism
