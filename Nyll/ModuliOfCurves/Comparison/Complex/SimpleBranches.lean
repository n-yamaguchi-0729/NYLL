/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Ring

/-!
# Continuous branches of a plane curve over the simple locus
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open Filter Polynomial

open scoped Topology

namespace Plane

/-- Divided differences in the fiber coordinate, including the diagonal.
Keeping both fiber coordinates free gives local uniqueness as well as
holomorphicity of continuous branches. -/
theorem divided_difference (p : ℂ[X][X]) :
    ∃ D : ℂ × ℂ × ℂ → ℂ, Continuous D ∧
      (∀ t u v, (p.map (evalRingHom t)).eval u - (p.map (evalRingHom t)).eval v =
        (u - v) * D (t, u, v)) ∧
      ∀ t u, D (t, u, u) = ((p.map (evalRingHom t)).derivative).eval u := by
  induction p using Polynomial.induction_on with
  | C a =>
    refine ⟨fun _ => 0, continuous_const, ?_, ?_⟩
    · intro t u v
      simp only [map_C, eval_C, sub_self, mul_zero]
    · intro t u
      simp only [map_C, derivative_C, eval_zero]
  | add p q hp hq =>
    obtain ⟨D, hD, eD, aD⟩ := hp
    obtain ⟨E, hE, eE, aE⟩ := hq
    refine ⟨fun x => D x + E x, hD.add hE, ?_, ?_⟩
    · intro t u v
      rw [Polynomial.map_add, eval_add, eval_add, mul_add, ← eD, ← eE]
      ring
    · intro t u
      rw [Polynomial.map_add, derivative_add, eval_add, ← aD, ← aE]
  | monomial n a ih =>
    obtain ⟨D, hD, eD, aD⟩ := ih
    let q := C a * X ^ n
    rw [pow_succ, ← mul_assoc]
    refine ⟨fun x => D x * x.2.1 + (q.map (evalRingHom x.1)).eval x.2.2,
      (hD.mul continuous_snd.fst).add ?_, ?_, ?_⟩
    · simp only [q, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, eval_mul,
        eval_C, eval_pow, eval_X, coe_evalRingHom]
      exact (a.continuous.comp continuous_fst).mul (continuous_snd.snd.pow n)
    · intro t u v
      change (q * X |>.map (evalRingHom t)).eval u -
        (q * X |>.map (evalRingHom t)).eval v = _
      simp only [Polynomial.map_mul, map_X, eval_mul, eval_X]
      rw [mul_add, ← mul_assoc (u - v), ← eD]
      ring
    · intro t u
      rw [Polynomial.map_mul, map_X, derivative_mul, derivative_X, mul_one, eval_add, eval_mul,
        eval_X, ← aD]

/-- The value of a fixed fiber coordinate is polynomial in the base. -/
theorem eval_fixed (p : ℂ[X][X]) (v t : ℂ) :
    (p.eval (C v)).eval t = (p.map (evalRingHom t)).eval v := by
  rw [eval_map]
  simpa only [coe_evalRingHom, eval_C] using
    (eval₂_at_apply (p := p) (evalRingHom t) (C v)).symm

/-- At a simple root every continuous local choice of root is holomorphic. -/
theorem differentiableAt_root (p : ℂ[X][X]) {f : ℂ → ℂ} {z : ℂ}
    (hf : ContinuousAt f z)
    (he : ∀ᶠ t in 𝓝 z, (p.map (evalRingHom t)).IsRoot (f t))
    (hn : ((p.map (evalRingHom z)).derivative).eval (f z) ≠ 0) :
    DifferentiableAt ℂ f z := by
  obtain ⟨D, hD, eD, aD⟩ := divided_difference p
  let q := p.eval (C (f z))
  have hq : q.eval z = 0 := (eval_fixed p (f z) z).trans he.self_of_nhds
  let E (t : ℂ) := D (t, f t, f z)
  have hE : ContinuousAt E z :=
    hD.continuousAt.comp (continuousAt_id.prodMk_nhds (hf.prodMk_nhds continuousAt_const))
  have hne : E z ≠ 0 := fun heq => hn ((aD z (f z)).symm.trans heq)
  suffices HasDerivAt f (-q.derivative.eval z / E z) z from this.differentiableAt
  rw [hasDerivAt_iff_tendsto_slope]
  have hd := hasDerivAt_iff_tendsto_slope.mp (q.hasDerivAt z)
  refine (hd.neg.div (hE.tendsto.mono_left nhdsWithin_le_nhds) hne).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds he,
    mem_nhdsWithin_of_mem_nhds (hE.eventually_ne hne)] with t ht hnt
  have eq : -q.eval t = (f t - f z) * E t := by
    have H := eD t (f t) (f z)
    rw [show (p.map (evalRingHom t)).eval (f t) = 0 from ht, zero_sub, ← eval_fixed] at H
    exact H
  simp only [Pi.div_apply, slope_def_field, hq, sub_zero]
  rw [← neg_div, eq, div_right_comm, mul_div_cancel_right₀ _ hnt]

/-- Near a simple root, two roots of the same specialized equation coincide. -/
theorem root_unique_near (p : ℂ[X][X]) {z u : ℂ}
    (hn : ((p.map (evalRingHom z)).derivative).eval u ≠ 0) :
    ∀ᶠ x : ℂ × ℂ × ℂ in 𝓝 (z, u, u),
      (p.map (evalRingHom x.1)).IsRoot x.2.1 →
      (p.map (evalRingHom x.1)).IsRoot x.2.2 → x.2.1 = x.2.2 := by
  obtain ⟨D, hD, eD, aD⟩ := divided_difference p
  have hne : D (z, u, u) ≠ 0 := by rwa [aD]
  filter_upwards [hD.continuousAt.eventually_ne hne] with x hx
  intro h k
  have e : (x.2.1 - x.2.2) * D x = 0 :=
    (eD x.1 x.2.1 x.2.2).symm.trans (sub_eq_zero.mpr (h.trans k.symm))
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hx)

end Plane

end Nyll.ModuliOfCurves.Comparison
