/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.MappingClass.Metrics
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Topology.UnitInterval

/-!
# Conformal changes of scale

Positive smooth functions multiply the squared norm, without changing
the conformal structure. Two such functions are joined by an explicit
positive straight-line path with continuous evaluation.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.MappingClass

open scoped Manifold ContDiff unitInterval

universe u

variable (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]

/-- The multiplicative group of smooth positive real functions. -/
def weyl : Subgroup (X → ℝˣ) where
  carrier := {f | ContMDiff model 𝓘(ℝ) ∞ (fun x => (f x : ℝ)) ∧ ∀ x, 0 < (f x : ℝ)}
  one_mem' := ⟨contMDiff_const, fun _ => one_pos⟩
  mul_mem' hf hg := ⟨hf.1.smul hg.1, fun x => mul_pos (hf.2 x) (hg.2 x)⟩
  inv_mem' {f} hf := by
    simp only [Set.mem_ofPred_eq, Pi.inv_apply, Units.val_inv_eq_inv_val]
    exact ⟨hf.1.inv₀ (fun x => (hf.2 x).ne'), fun x => inv_pos.mpr (hf.2 x)⟩

variable {X}

/-- The positive scale factor at a point. -/
abbrev scale (f : weyl X) (x : X) : ℝ := f.val x

theorem scale_smooth (f : weyl X) : ContMDiff model 𝓘(ℝ) ∞ (scale f) :=
  f.property.1

theorem scale_pos (f : weyl X) (x : X) : 0 < scale f x := f.property.2 x

@[ext]
theorem weyl_ext {a b : weyl X} (h : ∀ x : X, scale a x = scale b x) : a = b :=
  Subtype.ext (funext fun x => Units.ext (h x))

theorem scale_path (a b : weyl X) :
    ∃ f : I → weyl X, f 0 = a ∧ f 1 = b ∧
      Continuous (fun p : I × X => scale (f p.1) p.2) := by
  let s : I → X → ℝ := fun t x => (1 - (t : ℝ)) * scale a x + (t : ℝ) * scale b x
  have hp (t : I) (x : X) : 0 < s t x := by
    unfold s
    rcases t.property.1.eq_or_lt with h | h
    · rw [← h, sub_zero, one_mul, zero_mul, add_zero]
      exact scale_pos a x
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr t.property.2) (scale_pos a x).le)
        (mul_pos h (scale_pos b x))
  have hc (u : ℝ) : ContMDiff model 𝓘(ℝ) ∞ (fun _ : X => u) := contMDiff_const
  let f : I → weyl X := fun t =>
    ⟨fun x => Units.mk0 (s t x) (hp t x).ne',
      ((hc (1 - (t : ℝ))).smul (scale_smooth a)).add ((hc (t : ℝ)).smul (scale_smooth b)),
      hp t⟩
  refine ⟨f, weyl_ext fun x => ?_, weyl_ext fun x => ?_, ?_⟩
  · change s 0 x = _
    unfold s
    rw [show ((0 : I) : ℝ) = 0 from rfl, sub_zero, one_mul, zero_mul, add_zero]
  · change s 1 x = _
    unfold s
    rw [show ((1 : I) : ℝ) = 1 from rfl, sub_self, zero_mul, one_mul, zero_add]
  · change Continuous fun p : I × X => s p.1 p.2
    have ht : Continuous (fun p : I × X => (p.1 : ℝ)) :=
      continuous_subtypeVal.comp continuous_fst
    exact ((continuous_const.sub ht).mul ((scale_smooth a).continuous.comp continuous_snd)).add
      (ht.mul ((scale_smooth b).continuous.comp continuous_snd))

end Nyll.ModuliOfCurves.MappingClass
