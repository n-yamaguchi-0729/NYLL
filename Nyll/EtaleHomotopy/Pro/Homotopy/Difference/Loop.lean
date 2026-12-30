/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Difference.Collapse
public import Nyll.EtaleHomotopy.Pro.Homotopy.Transport.LocalSystem

/-!
# The based cube of a pair of fillings

After folding both cubes, follow the first in the positive direction
and the second in reverse. They agree on the common top face. The
other faces of both cubes are constant at the same basepoint.
-/

@[expose] public section

noncomputable section

open ContinuousMap
open scoped unitInterval Topology Topology.Homotopy

namespace EtaleHomotopy.Difference

open CellLift Higher.Collar

variable {n : ℕ} [NeZero n] {X : Type*} [TopologicalSpace X]

/-- The first half of the concatenated cube. -/
def first (z : Box n) : Box n := Function.update z 0 (clip (2 * z 0))

/-- The second half in reverse order. -/
def second (z : Box n) : Box n := Function.update z 0 (σ (clip (2 * z 0 - 1)))

@[fun_prop]
theorem continuous_first : Continuous (first (n := n)) :=
  continuous_id.update 0 (continuous_clip.comp (by fun_prop))

@[fun_prop]
theorem continuous_second : Continuous (second (n := n)) :=
  continuous_id.update 0 (unitInterval.continuous_symm.comp (continuous_clip.comp (by fun_prop)))

theorem seam (z : Box n) (h : (z 0 : ℝ) = 1 / 2) :
    first z = second z ∧ first z ∈ Cube.boundary (Fin n) := by
  rw [first, second, clip_one (by linarith), clip_zero (by linarith), unitInterval.symm_zero]
  exact ⟨rfl, 0, Or.inr (Function.update_self _ _ _)⟩

theorem first_side {z : Box n} (hz : z ∈ Cube.boundary (Fin n)) (h : (z 0 : ℝ) ≤ 1 / 2) :
    first z ∈ lateral n := by
  obtain ⟨i, hi⟩ := hz
  by_cases e : i = 0
  · subst i
    have h₀ : z 0 = 0 := hi.resolve_right fun h₁ ↦ by
      rw [h₁, Set.Icc.coe_one] at h
      linarith
    left
    rw [first, Function.update_self, h₀, Set.Icc.coe_zero, mul_zero, clip_zero le_rfl]
  · exact Or.inr ⟨i, e, by rw [first, Function.update_of_ne e]; exact hi⟩

theorem second_side {z : Box n} (hz : z ∈ Cube.boundary (Fin n)) (h : ¬ (z 0 : ℝ) ≤ 1 / 2) :
    second z ∈ lateral n := by
  obtain ⟨i, hi⟩ := hz
  by_cases e : i = 0
  · subst i
    have h₁ : z 0 = 1 := hi.resolve_left fun h₀ ↦ by
      rw [h₀, Set.Icc.coe_zero] at h
      linarith
    left
    rw [second, Function.update_self, h₁, Set.Icc.coe_one, clip_one (by norm_num),
      unitInterval.symm_one]
  · exact Or.inr ⟨i, e, by rw [second, Function.update_of_ne e]; exact hi⟩

/-- The two fillings glued after folding. -/
def pair (g h : Box n → X) (z : Box n) : X :=
  if (z 0 : ℝ) ≤ 1 / 2 then g ((folding n).fold (first z))
  else h ((folding n).fold (second z))

/-- The gluing is continuous also for parametrized pairs of fillings. -/
theorem continuous_pair {T : Type*} [TopologicalSpace T] {g h : T → Box n → X}
    (hg : Continuous (Function.uncurry g)) (hh : Continuous (Function.uncurry h))
    (e : ∀ t z, z ∈ Cube.boundary (Fin n) → g t z = h t z) :
    Continuous (fun w : T × Box n ↦ pair (g w.1) (h w.1) w.2) := by
  unfold pair
  refine Continuous.if_le (hg.comp (continuous_fst.prodMk
      ((folding n).fold.continuous.comp (continuous_first.comp continuous_snd))))
    (hh.comp (continuous_fst.prodMk
      ((folding n).fold.continuous.comp (continuous_second.comp continuous_snd))))
    (by fun_prop) continuous_const ?_
  intro w hw
  obtain ⟨he, hm⟩ := seam w.2 hw
  rw [← he]
  exact e _ _ (fold_boundary hm)

variable (g h : C(Box n, X)) (e : ∀ z, z ∈ Cube.boundary (Fin n) → g z = h z)

/-- A based cube measuring the difference of two fillings. -/
def loop : Ω^ (Fin n) X (g 0) := by
  have hc := continuous_pair (g := fun _ : Unit ↦ ⇑g) (h := fun _ ↦ ⇑h)
    (g.continuous.comp continuous_snd) (h.continuous.comp continuous_snd) (fun _ ↦ e)
  refine ⟨⟨pair g h, hc.comp (continuous_const (y := ()).prodMk continuous_id)⟩, ?_⟩
  intro z hz
  change pair g h z = _
  unfold pair
  split
  · next h₁ => exact congrArg g ((folding n).side _ (first_side hz h₁))
  · next h₂ =>
    exact (congrArg h ((folding n).side _ (second_side hz h₂))).trans
      (e 0 ⟨0, Or.inl rfl⟩).symm

end EtaleHomotopy.Difference
