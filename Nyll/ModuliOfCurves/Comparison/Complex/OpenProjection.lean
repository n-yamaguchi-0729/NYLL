/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Complex.FiniteProjection

/-!
# Openness of the map of complex points of a finite projection
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open Filter Polynomial

open scoped Topology

namespace Plane

private theorem root_bound (l : Multiset ℂ) (v : ℂ) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ w ∈ l, ε ≤ ‖v - w‖) :
    ε ^ l.card ≤ ‖(l.map (v - ·)).prod‖ := by
  induction l using Multiset.induction_on with
  | empty =>
    simp only [Multiset.card_zero, Multiset.map_zero, Multiset.prod_zero,
      pow_zero, norm_one, le_refl]
  | @cons w s ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, norm_mul]
    exact mul_le_mul (h w (Multiset.mem_cons_self _ _))
      (ih fun u hu => h u (Multiset.mem_cons_of_mem hu)) (pow_nonneg hε.le _) (norm_nonneg _)

/-- A monic polynomial in a family has some root nearby after small
perturbations, even when the original root has high multiplicity. -/
theorem nearby_root {p : ℂ[X][X]} (hp : p.Monic) {t v : ℂ}
    (hv : (p.map (evalRingHom t)).IsRoot v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 t, ∃ w, (p.map (evalRingHom z)).IsRoot w ∧ ‖v - w‖ < ε := by
  let q := p.eval (C v)
  have hz : ‖q.eval t‖ < ε ^ p.natDegree := by
    rw [show q.eval t = 0 from (eval_fixed p _ _).trans hv, norm_zero]
    exact pow_pos hε _
  filter_upwards [(q.continuous.norm.tendsto t).eventually (gt_mem_nhds hz)] with z he
  by_contra! h
  apply (not_le_of_gt he)
  have hs := IsAlgClosed.splits (p.map (evalRingHom z))
  change ε ^ p.natDegree ≤ ‖(p.eval (C v)).eval z‖
  rw [eval_fixed, hs.eval_eq_prod_roots_of_monic (hp.map _),
    ← hp.natDegree_map (evalRingHom z), hs.natDegree_eq_card_roots]
  exact root_bound _ v hε fun w hw => h w (isRoot_of_mem_roots hw)

end Plane

namespace ComplexPoint

variable {A : Type*} [CommRing A] [Algebra ℂ A]
variable [Algebra ℂ[X] A] [IsScalarTower ℂ ℂ[X] A] [Module.Finite ℂ[X] A]
variable [IsDomain A] [Module.IsTorsionFree ℂ[X] A]

/-- A finite dominant projection of an integral affine complex curve to
the affine line is open on complex points, including over branch values. -/
theorem open_coord : IsOpenMap (coord (A := A)) := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  have hs : (coord ⁻¹' {x.coord} \ {x}).Finite := (finite_coord x.coord).sdiff
  obtain ⟨b, hb, h⟩ := separate x hs (fun h => h.2 rfl)
  have hε := norm_pos_iff.mpr hb
  have hot : ∀ᶠ z in 𝓝 x.coord, ∀ y ∈ coord ⁻¹' {z},
      y ∈ U ∨ ‖x.eval b‖ / 2 ≤ ‖x.eval b - y.eval b‖ := by
    apply proper_coord.isClosedMap.eventually_nhds_fiber
    intro y hy
    by_cases e : y = x
    · subst y
      exact (eventually_mem_set.mpr (hU.mem_nhds hx)).mono fun _ h => Or.inl h
    · have hi : y.eval b = 0 := h y ⟨hy, e⟩
      have c : Continuous (fun w : ComplexPoint A => ‖x.eval b - w.eval b‖) :=
        (continuous_const.sub (continuous_eval b)).norm
      have hy' : ‖x.eval b‖ / 2 < ‖x.eval b - y.eval b‖ := by
        rw [hi, sub_zero]
        exact half_lt_self hε
      exact ((c.tendsto y).eventually (lt_mem_nhds hy')).mono fun _ h => Or.inr h.le
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℂ[X]) b)
  filter_upwards [hot, Plane.nearby_root hm (x.root b) (half_pos hε)] with z hz hr
  obtain ⟨w, hw, hd⟩ := hr
  obtain ⟨y, hy, e⟩ := Plane.lift_root b hw
  rw [← e] at hd
  exact ⟨⟨y⟩, (hz ⟨y⟩ hy).resolve_right hd.not_ge, hy⟩

end ComplexPoint

end Nyll.ModuliOfCurves.Comparison
