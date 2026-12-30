/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Prism.Chains
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Retraction of a geometric simplex onto a horn

Subtract the smallest barycentric coordinate among the vertices other
than the selected vertex, and move the removed mass to that vertex.
The resulting point is in the horn and the formula fixes the whole horn.
-/

@[expose] public section

noncomputable section

open Convexity

namespace EtaleHomotopy.GeometricHorn

variable {n : ℕ} (i : Fin (n + 2))

/-- The union of the codimension-one faces other than the omitted face. -/
def horn : Set (StdSimplex ℝ (Fin (n + 2))) :=
  {s | ∃ j, j ≠ i ∧ s.weights j = 0}

/-- There is at least one coordinate distinct from the selected one. -/
theorem others_nonempty : (Finset.univ.erase i).Nonempty :=
  (Finset.erase_nonempty (Finset.mem_univ i)).mpr Finset.univ_nontrivial

variable (s : StdSimplex ℝ (Fin (n + 2)))

/-- The least weight away from the selected vertex. -/
def minimum : ℝ := (Finset.univ.erase i).inf' (others_nonempty i) s.weights

theorem minimum_nonneg : 0 ≤ minimum i s :=
  Finset.le_inf' _ _ (fun j _ => s.nonneg j)

theorem minimum_le {j : Fin (n + 2)} (hj : j ≠ i) : minimum i s ≤ s.weights j :=
  Finset.inf'_le s.weights (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)

theorem minimum_eq_zero (h : s ∈ horn i) : minimum i s = 0 := by
  obtain ⟨j, hj, e⟩ := h
  exact le_antisymm ((minimum_le i s hj).trans_eq e) (minimum_nonneg i s)

theorem continuous_minimum : Continuous (minimum i) :=
  Continuous.finset_inf'_apply (f := fun j (t : StdSimplex ℝ (Fin (n + 2))) => t.weights j)
    (others_nonempty i) (fun j _ => StdSimplex.continuous_weights_apply ℝ j)

/-- Barycentric coordinates after transferring the minimum to the distinguished vertex. -/
def weight (j : Fin (n + 2)) : ℝ :=
  s.weights j - minimum i s + if i = j then ∑ _ : Fin (n + 2), minimum i s else 0

theorem weight_nonneg (j : Fin (n + 2)) : 0 ≤ weight i s j := by
  unfold weight
  by_cases h : i = j
  · rw [ite_eq_left h, sub_add_eq_add_sub]
    apply sub_nonneg.mpr
    have e : minimum i s ≤ ∑ _ : Fin (n + 2), minimum i s :=
      Finset.single_le_sum (f := fun _ => minimum i s)
        (fun _ _ => minimum_nonneg i s) (Finset.mem_univ i)
    exact e.trans (le_add_of_nonneg_left (s.nonneg j))
  · rw [ite_eq_right h, add_zero]
    exact sub_nonneg.mpr (minimum_le i s (Ne.symm h))

theorem weight_total : ∑ j, weight i s j = 1 := by
  unfold weight
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq_of_mem _
    i (fun _ => ∑ _ : Fin (n + 2), minimum i s) (Finset.mem_univ _),
    sub_add_cancel, s.total_of_fintype]

theorem continuous_weight (j : Fin (n + 2)) : Continuous (fun t => weight i t j) := by
  refine ((StdSimplex.continuous_weights_apply ℝ j).sub (continuous_minimum i)).add ?_
  by_cases h : i = j
  · simp only [h, ite_true]
    exact continuous_finsetSum _ (fun _ _ => continuous_minimum j)
  · simp only [ite_eq_right h]
    exact continuous_const

/-- Retraction of the geometric simplex onto the horn, as an endomorphism. -/
def retract : StdSimplex ℝ (Fin (n + 2)) where
  weights := Finsupp.equivFunOnFinite.symm (weight i s)
  nonneg := weight_nonneg i s
  total := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact weight_total i s

theorem continuous_retract : Continuous (retract i) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
  exact continuous_pi (continuous_weight i)

theorem retract_mem : retract i s ∈ horn i := by
  obtain ⟨j, hj, h⟩ := Finset.exists_mem_eq_inf' (others_nonempty i) s.weights
  have hj' := (Finset.mem_erase.mp hj).1
  refine ⟨j, hj', ?_⟩
  change weight i s j = 0
  rw [weight, ite_eq_right (Ne.symm hj'), add_zero, ← h]
  exact sub_self _

theorem retract_eq (h : s ∈ horn i) : retract i s = s := by
  apply StdSimplex.ext
  refine Finsupp.ext fun j => ?_
  change weight i s j = _
  rw [weight, minimum_eq_zero i s h, sub_zero, Finset.sum_const_zero, ite_self, add_zero]

/-- The continuous retraction with codomain restricted to the horn. -/
def retraction : C(StdSimplex ℝ (Fin (n + 2)), horn i) :=
  ⟨fun t => ⟨retract i t, retract_mem i t⟩, (continuous_retract i).subtype_mk _⟩

/-- The retraction is the identity on the geometric horn. -/
theorem retraction_val (z : horn i) : retraction i z.val = z :=
  Subtype.ext (retract_eq i z.val z.property)

end EtaleHomotopy.GeometricHorn
