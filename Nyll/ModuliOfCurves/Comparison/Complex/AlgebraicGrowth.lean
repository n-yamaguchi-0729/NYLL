/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Complex.FiniteExceptions
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Topology.Algebra.Polynomial

/-!
# A continuous Cauchy bound with polynomial growth
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open Filter Set Polynomial Asymptotics Bornology

namespace Plane

/-- A single real majorant for the roots of all specializations of a
monic equation. The sum, unlike the actual maximum, is easy to estimate
by polynomial growth uniformly across the exceptional fibers. -/
def bound (p : ℂ[X][X]) (z : ℂ) : ℝ :=
  (∑ i ∈ Finset.range p.natDegree, ‖(p.coeff i).eval z‖) + 1

theorem one_le_bound (p : ℂ[X][X]) (z : ℂ) : 1 ≤ bound p z :=
  le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem continuous_bound (p : ℂ[X][X]) : Continuous (bound p) :=
  (continuous_finsetSum _ fun i _ => (p.coeff i).continuous.norm).add continuous_const

theorem bound_growth (p : ℂ[X][X]) (d : ℕ) :
    ∃ n : ℕ, (fun z => bound p z ^ d) =O[cobounded ℂ] (· ^ n) := by
  let I := Finset.range p.natDegree
  let N := I.sup fun i => (p.coeff i).natDegree
  have he (i : ℕ) (hi : i ∈ I) :
      (fun z => ‖(p.coeff i).eval z‖) =O[cobounded ℂ] (· ^ N) :=
    ((p.coeff i).isBigO_cobounded_pow_natDegree.trans
      (isBigO_pow_pow_cobounded_of_le (Finset.le_sup
        (f := fun j => (p.coeff j).natDegree) hi))).norm_left
  have h1 : (fun _ : ℂ => (1 : ℝ)) =O[cobounded ℂ] (· ^ N) := by
    simpa only [pow_zero, norm_one] using
      (isBigO_pow_pow_cobounded_of_le (R := ℂ) (Nat.zero_le N)).norm_left
  have h : bound p =O[cobounded ℂ] (· ^ N) := (IsBigO.fun_sum he).add h1
  refine ⟨N * d, ?_⟩
  simpa only [pow_mul] using h.pow d

theorem norm_le_bound {p : ℂ[X][X]} (hp : p.Monic) (z u : ℂ)
    (h : (p.map (evalRingHom z)).IsRoot u) : ‖u‖ ≤ bound p z := by
  let q := p.map (evalRingHom z)
  have hq : q.Monic := hp.map _
  have ht := IsRoot.norm_lt_cauchyBound hq.ne_zero h
  rw [cauchyBound, hq.leadingCoeff, nnNorm_one, div_one] at ht
  have hs : (Finset.range q.natDegree).sup (fun i => ‖q.coeff i‖₊) ≤
      ∑ i ∈ Finset.range p.natDegree, ‖(p.coeff i).eval z‖₊ := by
    refine Finset.sup_le fun i hi => ?_
    dsimp only [q]
    rw [coeff_map, coe_evalRingHom]
    exact Finset.single_le_sum (f := fun j => ‖(p.coeff j).eval z‖₊)
      (fun _ _ => bot_le) (Finset.mem_range.mpr <|
        (Finset.mem_range.mp hi).trans_le natDegree_map_le)
  unfold bound
  simpa only [NNReal.coe_add, NNReal.coe_one, NNReal.coe_sum, coe_nnNorm] using
    NNReal.coe_le_coe.mpr (ht.le.trans (add_le_add_left hs 1))

end Plane

end Nyll.ModuliOfCurves.Comparison
