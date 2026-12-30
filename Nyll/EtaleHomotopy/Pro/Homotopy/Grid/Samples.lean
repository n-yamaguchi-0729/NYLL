/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Grid.Quantile
public import Mathlib.Order.PiLex
public import Mathlib.Topology.Order.Lattice

/-!
# The tuples of an edgewise subdivision

Sample the ordered coordinate intervals once in each of `r` equal
subintervals, using a common offset. Increasing the offset increases
each entry of the resulting tuple. Two such tuples interlace, even
if their offsets are unrelated.
-/

@[expose] public section

noncomputable section

open Convexity

namespace EtaleHomotopy.Grid

open Subdivision

variable {r n m : ℕ}

/-- The ordered list of all possible tuples. Only a chain of these
tuples receives positive weight at any given point. -/
abbrev Tuple (r n : ℕ) := Lex (Fin r → Fin (n + 1))

/-- The action of a map of the vertex sets. -/
def reindex (f : Fin (n + 1) → Fin (m + 1)) (a : Tuple r n) : Tuple r m :=
  toLex (f ∘ ofLex a)

/-- Sample with offset `s` in the `k`th interval of the uniform grid. -/
def sample (k : Fin r) (s : ℝ) : ℝ := ((k.val : ℝ) + s) / r

theorem sample_mem (k : Fin r) {s : ℝ} (hs : s ∈ Set.Ico 0 1) :
    sample k s ∈ Set.Ico 0 1 := by
  have hp : 0 < (r : ℝ) := by exact_mod_cast k.pos
  refine ⟨div_nonneg (add_nonneg (by positivity) hs.1) hp.le, ?_⟩
  rw [sample, div_lt_iff₀ hp, one_mul]
  exact (add_lt_add_right hs.2 _).trans_le (by exact_mod_cast k.isLt)

/-- Offsets which give the specified tuple. -/
def offsets (x : Simplex n) (a : Tuple r n) : Set ℝ :=
  {s | s ∈ Set.Ico 0 1 ∧ ∀ k, Occupies x (sample k s) (ofLex a k)}

theorem exists_offset (r : ℕ) (x : Simplex n) {s : ℝ} (hs : s ∈ Set.Ico 0 1) :
    ∃ a : Tuple r n, s ∈ offsets x a := by
  choose a ha using fun k : Fin r ↦ exists_occupies x (sample_mem k hs)
  exact ⟨toLex a, hs, ha⟩

theorem offsets_map {x : Simplex n} {a : Tuple r n} {s : ℝ} (h : s ∈ offsets x a)
    {f : Fin (n + 1) → Fin (m + 1)} (hf : Monotone f) :
    s ∈ offsets (StdSimplex.map f x) (reindex f a) :=
  ⟨h.1, fun k ↦ (h.2 k).map hf⟩

theorem entry_mono {x : Simplex n} {a b : Tuple r n} {s t : ℝ}
    (h : s ∈ offsets x a) (k : t ∈ offsets x b) (hst : s ≤ t) (i : Fin r) :
    ofLex a i ≤ ofLex b i :=
  (h.2 i).mono (k.2 i)
    (div_le_div_of_nonneg_right (add_le_add_right hst _) (by positivity))

theorem offset_unique {x : Simplex n} {a b : Tuple r n} {s : ℝ}
    (h : s ∈ offsets x a) (k : s ∈ offsets x b) : a = b :=
  ofLex.injective (funext fun i ↦
    le_antisymm (entry_mono h k le_rfl i) (entry_mono k h le_rfl i))

/-- On the support the lexicographic order is the coordinatewise order. -/
theorem entry_le {x : Simplex n} {a b : Tuple r n}
    (ha : (offsets x a).Nonempty) (hb : (offsets x b).Nonempty) (hab : a ≤ b) :
    ofLex a ≤ ofLex b := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  rcases le_total s t with h | h
  · exact entry_mono hs ht h
  · have hba : b ≤ a := Pi.toLex_monotone (entry_mono ht hs h)
    exact (congrArg ofLex (le_antisymm hab hba)).le

/-- The tuple entries interlace across consecutive grid intervals. -/
theorem interlace {x : Simplex n} {a b : Tuple r n}
    (ha : (offsets x a).Nonempty) (hb : (offsets x b).Nonempty)
    {i j : Fin r} (h : i < j) : ofLex a i ≤ ofLex b j := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  apply (hs.2 i).mono (ht.2 j)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg r)
  have h' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast h
  exact ((add_le_add_right hs.1.2.le _).trans h').trans (le_add_of_nonneg_right ht.1.1)

variable [NeZero r]

/-- Left endpoint of the offset interval. -/
def lower (x : Simplex n) (a : Tuple r n) : ℝ :=
  max 0 (Finset.univ.sup' Finset.univ_nonempty fun i ↦
    (r : ℝ) * before x (ofLex a i) - i.val)

/-- Right endpoint of the offset interval. -/
def upper (x : Simplex n) (a : Tuple r n) : ℝ :=
  min 1 (Finset.univ.inf' Finset.univ_nonempty fun i ↦
    (r : ℝ) * through x (ofLex a i) - i.val)

@[fun_prop]
theorem continuous_lower (a : Tuple r n) : Continuous (fun x ↦ lower x a) := by
  unfold lower
  refine continuous_const.max (Continuous.finset_sup'_apply
    (f := fun i (x : Simplex n) ↦ (r : ℝ) * before x (ofLex a i) - i.val)
    Finset.univ_nonempty ?_)
  intro i _
  exact (continuous_const.mul (continuous_before _)).sub continuous_const

@[fun_prop]
theorem continuous_upper (a : Tuple r n) : Continuous (fun x ↦ upper x a) := by
  unfold upper
  refine continuous_const.min (Continuous.finset_inf'_apply
    (f := fun i (x : Simplex n) ↦ (r : ℝ) * through x (ofLex a i) - i.val)
    Finset.univ_nonempty ?_)
  intro i _
  exact (continuous_const.mul (continuous_through _)).sub continuous_const

/-- Every offset fiber is a half-open interval with continuous endpoints. -/
theorem offsets_eq (x : Simplex n) (a : Tuple r n) :
    offsets x a = Set.Ico (lower x a) (upper x a) := by
  have hp : 0 < (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne r)
  ext s
  simp only [offsets, Set.mem_ofPred_eq, Set.mem_Ico, Occupies, sample,
    le_div_iff₀ hp, div_lt_iff₀ hp, lower, upper, max_le_iff, lt_min_iff,
    Finset.sup'_le_iff, Finset.lt_inf'_iff, Finset.mem_univ, forall_true_left]
  constructor
  · rintro ⟨⟨h, k⟩, e⟩
    exact ⟨⟨h, fun i ↦ by linarith only [(e i).1]⟩, k,
      fun i ↦ by linarith only [(e i).2]⟩
  · rintro ⟨⟨h, e⟩, k, g⟩
    exact ⟨⟨h, k⟩, fun i ↦ ⟨by linarith only [e i], by linarith only [g i]⟩⟩

end EtaleHomotopy.Grid
