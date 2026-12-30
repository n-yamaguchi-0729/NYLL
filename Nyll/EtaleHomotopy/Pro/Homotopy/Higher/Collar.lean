/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Map

/-!
# A collar of the cubical boundary

Clamp the coordinates of the dilation by two about the center.
Outside the central cube at least one coordinate is clamped. This
allows a moving base point to be inserted along the outer collar,
while leaving the boundary fixed as a set throughout a deformation.
-/

@[expose] public section

noncomputable section

open scoped unitInterval Topology

namespace EtaleHomotopy.Higher.Collar

variable {N : Type}

/-- Restrict a real parameter to the unit interval. -/
def clip (r : ℝ) : I := Set.projIcc 0 1 zero_le_one r

@[fun_prop]
theorem continuous_clip : Continuous clip := continuous_projIcc (h := zero_le_one)

theorem clip_zero {r : ℝ} (h : r ≤ 0) : clip r = 0 :=
  Set.projIcc_of_le_left zero_le_one h

theorem clip_one {r : ℝ} (h : 1 ≤ r) : clip r = 1 :=
  Set.projIcc_of_right_le zero_le_one h

/-- Interpolate between two parameters. -/
def mix (t a b : I) : I := clip ((1 - t.val) * a.val + t.val * b.val)

@[fun_prop]
theorem continuous_mix {Z : Type*} [TopologicalSpace Z] {t a b : Z → I}
    (ht : Continuous t) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun z ↦ mix (t z) (a z) (b z)) := by
  unfold mix
  fun_prop

theorem mix_zero (a b : I) : mix 0 a b = a := by
  unfold mix
  rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
  exact Set.projIcc_val zero_le_one a

theorem mix_one (a b : I) : mix 1 a b = b := by
  unfold mix
  rw [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
  exact Set.projIcc_val zero_le_one b

theorem mix_self (t a : I) : mix t a a = a := by
  unfold mix
  rw [sub_mul, one_mul, sub_add_cancel]
  exact Set.projIcc_val zero_le_one a

/-- Double the central cube, clamping on the outer collar. -/
def spread (z : N → I) (i : N) : I := clip (2 * (z i : ℝ) - 1 / 2)

@[fun_prop]
theorem continuous_spread : Continuous (spread (N := N)) :=
  continuous_pi fun i ↦ continuous_clip.comp (by fun_prop)

private theorem spread_end (z : N → I) (i : N) (h : z i = 0 ∨ z i = 1) :
    spread z i = z i := by
  unfold spread
  rcases h with h | h
  · rw [h, Set.Icc.coe_zero]
    exact clip_zero (by norm_num)
  · rw [h, Set.Icc.coe_one]
    exact clip_one (by norm_num)

/-- Deforming a boundary point towards its spread preserves membership in the boundary. -/
theorem mix_mem {z : N → I} (hz : z ∈ Cube.boundary N) (t : I) :
    (fun i ↦ mix t (z i) (spread z i)) ∈ Cube.boundary N := by
  obtain ⟨i, hi⟩ := hz
  refine ⟨i, ?_⟩
  simp only [spread_end z i hi, mix_self]
  exact hi

variable [Fintype N] [Nonempty N]

/-- Twice the maximum deviation from the center. -/
def radius (z : N → I) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ |2 * (z i : ℝ) - 1|

@[fun_prop]
theorem continuous_radius : Continuous (radius (N := N)) :=
  Continuous.finset_sup'_apply (f := fun i (z : N → I) ↦ |2 * (z i : ℝ) - 1|)
    Finset.univ_nonempty (by intros; fun_prop)

/-- The depth parameter runs from zero on the central cube to one on the boundary. -/
def depth (z : N → I) : I := clip (2 * radius z - 1)

@[fun_prop]
theorem continuous_depth : Continuous (depth (N := N)) := by
  unfold depth
  fun_prop

theorem depth_zero {z : N → I} (hz : radius z ≤ 1 / 2) : depth z = 0 :=
  clip_zero (by linarith)

theorem depth_one {z : N → I} (hz : z ∈ Cube.boundary N) : depth z = 1 := by
  obtain ⟨i, hi⟩ := hz
  have h : |2 * (z i : ℝ) - 1| ≤ radius z :=
    Finset.le_sup' (fun j ↦ |2 * (z j : ℝ) - 1|) (Finset.mem_univ i)
  rcases hi with hi | hi <;> rw [hi] at h <;> norm_num at h <;> exact clip_one (by linarith)

/-- Every point in the outer collar is mapped to the boundary. -/
theorem spread_mem {z : N → I} (hz : 1 / 2 ≤ radius z) :
    spread z ∈ Cube.boundary N := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j ↦ |2 * (z j : ℝ) - 1|)
  change radius z = _ at hi
  rw [hi, le_abs] at hz
  exact ⟨i, hz.elim (fun h ↦ Or.inr (clip_one (by linarith)))
    (fun h ↦ Or.inl (clip_zero (by linarith)))⟩

end EtaleHomotopy.Higher.Collar
