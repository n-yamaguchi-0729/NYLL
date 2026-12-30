/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Surface

/-!
# Collapsing all but the top face by a homotopy

First widen the top face. Next move its outer collar down the sides.
Finally contract the part now lying on the bottom face to the origin.
At every step the entire map takes values in the cubical boundary.
-/

@[expose] public section

noncomputable section

open scoped unitInterval

namespace EtaleHomotopy.CellLift.Surface

open Higher.Collar

variable {n : ℕ}

/-- Collar depth, with the empty collar convention for dimension zero. -/
def pressure : {n : ℕ} → Box n → I
  | 0, _ => 0
  | _ + 1, x => depth x

@[fun_prop]
theorem continuous_pressure : Continuous (pressure (n := n)) := by
  cases n with
  | zero => exact continuous_const
  | succ n => exact continuous_depth

theorem pressure_one {x : Box n} (h : x ∈ Cube.boundary (Fin n)) : pressure x = 1 := by
  cases n with
  | zero => exact (Fin.elim0 h.choose)
  | succ n => exact depth_one h

theorem spread_or_zero (x : Box n) :
    spread x ∈ Cube.boundary (Fin n) ∨ pressure x = 0 := by
  cases n with
  | zero => exact Or.inr rfl
  | succ n => exact (le_total (1 / 2) (radius x)).imp spread_mem depth_zero

/-- First stage, stretching the transverse coordinates. -/
def widen (s : I) (z : Surface n) : Surface n :=
  ⟨join (z.val 0) (fun i ↦ mix s (tail z.val i) (spread (tail z.val) i)),
    join_mem (((mem_iff z.val).mp z.property).imp_right (fun h ↦
      h.imp_right (fun e ↦ mix_mem e s)))⟩

/-- Height after moving the outer collar down the sides. -/
def altitude (z : Surface n) : I :=
  z.val 0 * σ (clip (2 * (pressure (tail z.val)).val))

/-- Second stage, moving the outer collar onto the bottom face. -/
def lower (s : I) (z : Surface n) : Surface n := by
  refine ⟨join (mix s (z.val 0) (altitude z)) (spread (tail z.val)), join_mem ?_⟩
  rcases spread_or_zero (tail z.val) with h | h
  · exact Or.inr (Or.inr h)
  have ht : altitude z = z.val 0 := by
    rw [altitude, h, Set.Icc.coe_zero, mul_zero, clip_zero le_rfl, unitInterval.symm_zero, mul_one]
  rw [ht, mix_self]
  rcases (mem_iff z.val).mp z.property with h' | h' | h'
  · exact Or.inl h'
  · exact Or.inr (Or.inl h')
  · exact (zero_ne_one (h.symm.trans (pressure_one h'))).elim

/-- Amount by which to contract the transverse coordinates to the origin. -/
def amount (z : Surface n) : I :=
  max (σ (z.val 0)) (clip (2 * (pressure (tail z.val)).val - 1))

theorem side_values {z : Surface n} (hz : z ∈ side n) :
    altitude z = 0 ∧ amount z = 1 := by
  rcases hz with h | h
  · rw [altitude, h, zero_mul, amount, h, unitInterval.symm_zero,
      max_eq_left unitInterval.le_one']
    exact ⟨rfl, rfl⟩
  · rw [altitude, amount, pressure_one h, Set.Icc.coe_one, clip_one (by norm_num),
      clip_one (by norm_num), unitInterval.symm_one, mul_zero, max_eq_right unitInterval.le_one']
    exact ⟨rfl, rfl⟩

theorem zero_or_zero (z : Surface n) : altitude z = 0 ∨ amount z = 0 := by
  rcases cases_point z with h | h
  · rcases le_total 1 (2 * (pressure (tail z.val)).val) with hx | hx
    · left
      rw [altitude, clip_one hx, unitInterval.symm_one, mul_zero]
    · right
      rw [amount, h, unitInterval.symm_one, clip_zero (sub_nonpos.mpr hx), max_self]
  · exact Or.inl (side_values h).1

/-- Third stage, contracting to the origin inside the bottom face. -/
def squash (s : I) (z : Surface n) : Surface n := by
  refine ⟨join (altitude z) (fun i ↦ mix (s * amount z) (spread (tail z.val) i) 0),
    join_mem ?_⟩
  rcases zero_or_zero z with h | h
  · exact Or.inl h
  simp only [h, mul_zero, mix_zero]
  have he := (mem_iff _).mp (lower 1 z).property
  change mix 1 (z.val 0) (altitude z) = 0 ∨ mix 1 (z.val 0) (altitude z) = 1 ∨
    spread (tail z.val) ∈ Cube.boundary (Fin n) at he
  rwa [mix_one] at he

theorem squash_side {z : Surface n} (hz : z ∈ side n) : squash 1 z = origin n := by
  apply Subtype.ext
  obtain ⟨h, h'⟩ := side_values hz
  change join _ (fun i ↦ mix _ _ _) = join 0 0
  simp only [h, h', mul_one, mix_one]
  rfl

end EtaleHomotopy.CellLift.Surface
