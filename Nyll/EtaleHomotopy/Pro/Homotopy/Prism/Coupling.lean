/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Prism.Marginals

/-!
# The ordered coupling

Every pair of marginals on a prism admits exactly one joint distribution
supported on a chain. Existence uses a cut of the bottom layer. Uniqueness
follows because any unequal weights force crossings.
-/

@[expose] public section

open Convexity

namespace EtaleHomotopy.Prism

variable {n : ℕ}

/-- Every point of the prism is represented on a chain of vertices. -/
theorem exists_ordered_coord (z : StdSimplex ℝ (Fin n) × unitInterval) :
    ∃ p : StdSimplex ℝ (Fin n × Fin 2), Ordered p ∧ coord p = z := by
  rcases z with ⟨x, t⟩
  obtain ⟨y, hy, hy', hy''⟩ := exists_lower_weights x.weights (fun _ ↦
    StdSimplex.weights_nonneg _) (1 - t.val) (sub_nonneg.mpr t.property.2)
      (by rw [x.total_of_fintype]; exact sub_le_self _ t.property.1)
  let w : Fin n × Fin 2 → ℝ :=
    fun a ↦ if a.2 = 0 then y a.1 else x.weights a.1 - y a.1
  have wl (i : Fin n) : w (i, 0) = y i := rfl
  have wu (i : Fin n) : w (i, 1) = x.weights i - y i := rfl
  have hn : ∀ i, 0 ≤ w i := by
    rintro ⟨i, k⟩
    unfold w
    split
    · exact (hy i).1
    · exact sub_nonneg.mpr (hy i).2
  have hw : ∑ i, w i = 1 := by
    rw [Fintype.sum_prod_type, ← x.total_of_fintype]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Fin.sum_univ_two, wl, wu, add_sub_cancel]
  let p : StdSimplex ℝ (Fin n × Fin 2) :=
    ⟨Finsupp.equivFunOnFinite.symm w, hn, by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      exact hw⟩
  refine ⟨p, ordered_of_le p ?_, Prod.ext ?_ ?_⟩
  · change ∀ i j, y i ≠ 0 → x.weights j - y j ≠ 0 → i ≤ j
    intro i j hi hj
    exact hy'' i j (lt_of_le_of_ne (hy i).1 hi.symm)
      (lt_of_le_of_ne (hy j).2 (sub_ne_zero.mp hj).symm)
  · change p.map Prod.fst = x
    refine StdSimplex.ext (Finsupp.ext fun i ↦ ?_)
    rw [fst_weight]
    exact add_sub_cancel _ _
  · apply Subtype.ext
    change (p.map Prod.snd).weights 1 = t.val
    have h := (p.map Prod.snd).total_fin_two
    rw [snd_weight p 0] at h
    change (∑ i, y i) + _ = _ at h
    linarith only [h, hy']

variable {p q : StdSimplex ℝ (Fin n × Fin 2)}

private theorem row_eq (h : coord p = coord q) (i : Fin n) :
    p.weights (i, 0) + p.weights (i, 1) = q.weights (i, 0) + q.weights (i, 1) := by
  rw [← fst_weight, ← fst_weight]
  exact congrArg (fun z ↦ z.weights i) (show p.map Prod.fst = q.map Prod.fst from
    congrArg Prod.fst h)

private theorem lower_eq (h : coord p = coord q) :
    ∑ i, p.weights (i, 0) = ∑ i, q.weights (i, 0) := by
  rw [← snd_weight, ← snd_weight]
  have he : (p.map Prod.snd).weights 1 = (q.map Prod.snd).weights 1 :=
    congrArg (fun z ↦ z.2.val) h
  linarith only [he, (p.map Prod.snd).total_fin_two, (q.map Prod.snd).total_fin_two]

private theorem positive_upper (h : coord p = coord q) {i : Fin n}
    (hi : p.weights (i, 0) < q.weights (i, 0)) : p.weights (i, 1) ≠ 0 := by
  have hq : 0 ≤ q.weights (i, 1) := StdSimplex.weights_nonneg _
  exact ne_of_gt (by linarith only [hq, row_eq h i, hi])

private theorem lower_le (hp : Ordered p) (hq : Ordered q)
    (h : coord p = coord q) (i : Fin n) : p.weights (i, 0) ≤ q.weights (i, 0) := by
  by_contra! hi
  have hj : ∃ j, p.weights (j, 0) < q.weights (j, 0) := by
    by_contra! hn
    exact (lower_eq h).symm.not_lt
      (Finset.sum_lt_sum (fun j _ ↦ hn j) ⟨i, Finset.mem_univ i, hi⟩)
  obtain ⟨j, hj⟩ := hj
  have hij := hp.le (ne_of_gt (lt_of_le_of_lt (StdSimplex.weights_nonneg _) hi))
    (positive_upper h hj)
  have hji := hq.le (ne_of_gt (lt_of_le_of_lt (StdSimplex.weights_nonneg _) hj))
    (positive_upper h.symm hi)
  rw [le_antisymm hij hji] at hi
  exact hi.not_ge hj.le

/-- Ordered couplings with the same marginals coincide. -/
theorem Ordered.eq (hp : Ordered p) (hq : Ordered q) (h : coord p = coord q) : p = q := by
  refine StdSimplex.ext (Finsupp.ext fun ⟨i, k⟩ ↦ ?_)
  have hl := le_antisymm (lower_le hp hq h i) (lower_le hq hp h.symm i)
  suffices ∀ k : Fin 2, p.weights (i, k) = q.weights (i, k) from this k
  refine Fin.forall_fin_two.mpr ⟨hl, ?_⟩
  linarith only [hl, row_eq h i]

end EtaleHomotopy.Prism
