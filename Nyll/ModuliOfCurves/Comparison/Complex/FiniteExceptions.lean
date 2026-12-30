/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Polynomial.Basic

/-!
# Polynomial extension across finitely many exceptional fibers
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open Filter Set Polynomial Asymptotics Bornology

open scoped Topology

private theorem extend_finite {s : Set ℂ} (hs : s.Finite) {g : ℂ → ℝ}
    (hg : Continuous g) (f : ℂ → ℂ) (hd : ∀ z ∉ s, DifferentiableAt ℂ f z)
    (hb : ∀ z ∉ s, ‖f z‖ ≤ g z) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ ∀ z ∉ s, h z = f z := by
  classical
  induction s, hs using Set.Finite.induction_on generalizing f with
  | empty => exact ⟨f, fun z => hd z (notMem_empty _), fun _ _ => rfl⟩
  | @insert a s ha hs ih =>
    let U := sᶜ ∩ {z : ℂ | g z < g a + 1}
    have hu : U ∈ 𝓝 a :=
      inter_mem (hs.isClosed.isOpen_compl.mem_nhds ha)
        ((hg.tendsto a).eventually (gt_mem_nhds (lt_add_one _)))
    have hs' : ∀ z ∈ U \ {a}, z ∉ insert a s :=
      fun z hz h => (mem_insert_iff.mp h).elim hz.2 hz.1.1
    let F := Function.update f a (limUnder (𝓝[≠] a) f)
    have hF : DifferentiableAt ℂ F a := by
      refine (Complex.differentiableOn_update_limUnder_of_bddAbove hu
        (fun z hz => (hd z (hs' z hz)).differentiableWithinAt) ?_).differentiableAt hu
      refine ⟨g a + 1, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact (hb z (hs' z hz)).trans hz.1.2.le
    have eq (z : ℂ) (h : z ≠ a) : F z = f z := Function.update_of_ne h _ _
    have hD (z : ℂ) (hz : z ∉ s) : DifferentiableAt ℂ F z := by
      by_cases e : z = a
      · exact e.symm ▸ hF
      · exact (hd z (mt mem_insert_iff.mp (not_or.mpr ⟨e, hz⟩))).congr_of_eventuallyEq
          ((eventually_ne_nhds e).mono eq)
    have hB (z : ℂ) (hz : z ∉ s) : ‖F z‖ ≤ g z := by
      by_cases e : z = a
      · subst z
        refine le_of_tendsto_of_tendsto
          (hF.continuousAt.norm.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ)))
          ((hg.tendsto a).mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds hu, self_mem_nhdsWithin] with y hy hy'
        rw [eq y hy']
        exact hb y (hs' y ⟨hy, hy'⟩)
      · rw [eq z e]
        exact hb z (mt mem_insert_iff.mp (not_or.mpr ⟨e, hz⟩))
    obtain ⟨h, dh, he⟩ := ih F hD hB
    refine ⟨h, dh, fun z hz => ?_⟩
    obtain ⟨e, hzs⟩ := not_or.mp (mt mem_insert_iff.mpr hz)
    exact (he z hzs).trans (eq z e)

/-- A holomorphic function outside a finite set which is dominated by
a continuous majorant of polynomial growth agrees there with a polynomial. -/
theorem polynomial_of_finite_exceptions {s : Set ℂ} (hs : s.Finite) {g : ℂ → ℝ}
    (hg : Continuous g) {n : ℕ} (ho : g =O[cobounded ℂ] (· ^ n))
    (f : ℂ → ℂ) (hd : ∀ z ∉ s, DifferentiableAt ℂ f z)
    (hb : ∀ z ∉ s, ‖f z‖ ≤ g z) :
    ∃ P : ℂ[X], ∀ z ∉ s, P.eval z = f z := by
  obtain ⟨h, dh, he⟩ := extend_finite hs hg f hd hb
  have big : h =O[cobounded ℂ] g := by
    apply IsBigO.of_bound'
    filter_upwards [show sᶜ ∈ cobounded ℂ from hs.isBounded] with z hz
    rw [he z hz]
    exact (hb z hz).trans (Real.le_norm_self _)
  obtain ⟨P, _, rfl⟩ := dh.exists_eq_polynomial_eval_of_isBigO_pow (big.trans ho)
  exact ⟨P, he⟩

end Nyll.ModuliOfCurves.Comparison
