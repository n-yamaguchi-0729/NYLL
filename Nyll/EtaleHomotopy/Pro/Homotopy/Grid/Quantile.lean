/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Subdivision.Mesh

/-!
# Ordered barycentric coordinates

Read a simplex point as a probability vector on its ordered vertices.
The half-open intervals of lengths given by its coordinates partition
the unit interval up to the right endpoint. The vertex containing a
parameter is natural under every monotone map, including degeneracies.
-/

@[expose] public section

noncomputable section

open Convexity

namespace EtaleHomotopy.Grid

open Subdivision

variable {n m : ℕ}

/-- The contribution of the vertices in a finite subset. -/
def mass (x : Simplex n) (s : Finset (Fin (n + 1))) : ℝ := ∑ i ∈ s, x.weights i

theorem mass_mono (x : Simplex n) {s t : Finset (Fin (n + 1))} (h : s ⊆ t) :
    mass x s ≤ mass x t :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ ↦ x.nonneg i)

theorem mass_map (x : Simplex n) (f : Fin (n + 1) → Fin (m + 1)) (s : Finset (Fin (m + 1))) :
    mass (StdSimplex.map f x) s = mass x (Finset.univ.filter fun i ↦ f i ∈ s) := by
  let g := fun j (w : ℝ) ↦ if j ∈ s then w else 0
  have hz (j) : g j 0 = 0 := ite_self _
  have ha (j) (a b : ℝ) : g j (a + b) = g j a + g j b := by
    unfold g
    split <;> simp only [add_zero]
  have h := Finsupp.sum_mapDomain_index (f := f) (s := x.weights) hz ha
  rw [Finsupp.sum_fintype _ _ hz, Finsupp.sum_fintype _ _ (fun i ↦ hz (f i))] at h
  unfold mass
  rw [StdSimplex.weights_map, Finset.sum_filter]
  simpa only [g, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] using h

/-- The left endpoint of a vertex interval. -/
def before (x : Simplex n) (i : Fin (n + 1)) := mass x (Finset.Iio i)

/-- The right endpoint of a vertex interval. -/
def through (x : Simplex n) (i : Fin (n + 1)) := mass x (Finset.Iic i)

@[fun_prop]
theorem continuous_before (i : Fin (n + 1)) : Continuous (fun x : Simplex n ↦ before x i) := by
  unfold before mass
  fun_prop

@[fun_prop]
theorem continuous_through (i : Fin (n + 1)) : Continuous (fun x : Simplex n ↦ through x i) := by
  unfold through mass
  fun_prop

/-- A parameter belongs to the half-open interval of the specified vertex. -/
def Occupies (x : Simplex n) (s : ℝ) (i : Fin (n + 1)) : Prop :=
  before x i ≤ s ∧ s < through x i

theorem Occupies.mono {x : Simplex n} {s t : ℝ} {i j : Fin (n + 1)}
    (h : Occupies x s i) (k : Occupies x t j) (e : s ≤ t) : i ≤ j := by
  by_contra! hij
  have ht : through x j ≤ before x i :=
    mass_mono x (fun _ ha ↦ Finset.mem_Iio.mpr ((Finset.mem_Iic.mp ha).trans_lt hij))
  exact k.2.not_ge (ht.trans (h.1.trans e))

theorem Occupies.map {x : Simplex n} {s : ℝ} {i : Fin (n + 1)}
    (h : Occupies x s i) {f : Fin (n + 1) → Fin (m + 1)} (hf : Monotone f) :
    Occupies (StdSimplex.map f x) s (f i) := by
  constructor
  · unfold before
    rw [mass_map]
    exact (mass_mono x (t := Finset.Iio i) fun _ hj ↦ Finset.mem_Iio.mpr
      (hf.reflect_lt (Finset.mem_Iio.mp (Finset.mem_filter.mp hj).2))).trans h.1
  · unfold through
    rw [mass_map]
    exact h.2.trans_le (mass_mono x fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.mem_Iic.mpr (hf (Finset.mem_Iic.mp hj))⟩)

theorem exists_occupies (x : Simplex n) {s : ℝ} (hs : s ∈ Set.Ico 0 1) :
    ∃ i, Occupies x s i := by
  let S := Finset.univ.filter fun i ↦ s < through x i
  have e : through x (Fin.last n) = 1 := by
    have eq : Finset.Iic (Fin.last n) = Finset.univ :=
      Finset.eq_univ_of_forall fun i ↦ Finset.mem_Iic.mpr (Fin.le_last i)
    rw [through, mass, eq]
    exact sum_weights x
  have hS : S.Nonempty :=
    ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.2.trans_eq e.symm⟩⟩
  refine ⟨S.min' hS, ?_, (Finset.mem_filter.mp (S.min'_mem hS)).2⟩
  generalize he : S.min' hS = i
  cases i using Fin.cases with
  | zero =>
    have h : Finset.Iio (0 : Fin (n + 1)) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun j hj ↦ (Fin.not_lt_zero j) (Finset.mem_Iio.mp hj)
    rw [before, mass, h, Finset.sum_empty]
    exact hs.1
  | succ j =>
    have h : Finset.Iio j.succ = Finset.Iic j.castSucc := by
      ext k
      rw [Finset.mem_Iio, Finset.mem_Iic]
      exact Nat.lt_succ_iff
    rw [before, h]
    by_contra! ha
    have hm : j.castSucc ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
    exact Fin.castSucc_lt_succ.not_ge (he ▸ S.min'_le _ hm)

end EtaleHomotopy.Grid
