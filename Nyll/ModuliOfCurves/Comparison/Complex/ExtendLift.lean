/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Complex.Basic

/-!
# Reaching a branch point by lifting a segment
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open Filter Set

open scoped Topology

namespace Sheets

variable {E : Type*} [TopologicalSpace E] {p : E → ℂ}

/-- A lift approaching an exceptional value extends continuously if
it stays on the side of a single point of the special fiber. -/
private theorem join_of_lift (hp : IsClosedMap p) (x : E)
    {V : Set E} (hv : IsOpen V) (ho : ∀ y, p y = p x → y ≠ x → y ∈ V)
    (f : ℝ → ℂ) (hf : Continuous f) (hz : f 0 = p x)
    (F : C(Ioi (0 : ℝ), E)) (hF : ∀ t, p (F t) = f t) (hs : ∀ t, F t ∉ V)
    (u : Ioi (0 : ℝ)) : Joined x (F u) := by
  let g (t : ℝ) := if h : 0 < t then F ⟨t, h⟩ else x
  have he (t : ℝ) (h : 0 < t) : g t = F ⟨t, h⟩ := dite_eq_left h
  have hx (t : ℝ) (h : t ≤ 0) : g t = x := dite_eq_right h.not_gt
  have hC : ContinuousOn g (Ioi 0) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have eq : (Ioi 0).domRestrict g = F := funext fun t => he t t.property
    rw [eq]
    exact F.continuous
  have hg : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro t
    rcases lt_trichotomy t 0 with neg | rfl | pos
    · exact continuousAt_const.congr_of_eventuallyEq
        ((gt_mem_nhds neg).mono fun r h => hx r h.le)
    · rw [ContinuousAt, hx 0 le_rfl]
      refine tendsto_def.mpr fun W hw => ?_
      have h : ∀ᶠ z in 𝓝 (p x), ∀ y ∈ p ⁻¹' {z}, y ∈ W ∨ y ∈ V := by
        apply hp.eventually_nhds_fiber
        intro y hy
        by_cases e : y = x
        · subst y
          exact (eventually_mem_set.mpr hw).mono fun _ h => Or.inl h
        · exact (eventually_mem_set.mpr (hv.mem_nhds (ho y hy e))).mono fun _ h => Or.inr h
      have ht : Tendsto f (𝓝 0) (𝓝 (p x)) := hz ▸ hf.tendsto 0
      filter_upwards [ht.eventually h] with r hr
      change g r ∈ W
      rcases le_or_gt r 0 with h | h
      · rw [hx r h]
        exact mem_of_mem_nhds hw
      · rw [he r h]
        exact (hr (F ⟨r, h⟩) (hF _)).resolve_right (hs _)
    · exact hC.continuousAt (isOpen_Ioi.mem_nhds pos)
  have h := (PathConnectedSpace.joined (0 : ℝ) u.val).map hg
  rw [hx 0 le_rfl, he u u.property] at h
  exact h

/-- For an open and closed map with finite fibers which is a covering
outside a finite subset of the complex plane, every point can be joined
to the preimage of that complement. -/
theorem joined_to_regular [T2Space E] (hp : IsClosedMap p) (ho : IsOpenMap p)
    (hf : ∀ z, (p ⁻¹' {z}).Finite)
    {s : Set ℂ} (hs : s.Finite) (hc : IsCoveringMapOn p sᶜ) (x : E) :
    ∃ y, p y ∉ s ∧ Joined x y := by
  have hF : ((p ⁻¹' {p x}) \ {x}).Finite := (hf _).sdiff
  obtain ⟨U, V, hu, hv, hx, hV, huv⟩ := SeparatedNhds.of_isCompact_isCompact
    (isCompact_singleton (x := x)) hF.isCompact
    (Set.disjoint_left.mpr fun _ h h' => h'.2 h)
  have hxu : x ∈ U := hx rfl
  have hsep (y : E) (h : p y = p x) (e : y ≠ x) : y ∈ V := hV ⟨h, e⟩
  have he : ∀ᶠ z in 𝓝 (p x), ∀ y ∈ p ⁻¹' {z}, y ∈ U ∪ V := by
    apply hp.eventually_nhds_fiber
    intro y hy
    have hy' : y ∈ U ∪ V := (eq_or_ne y x).elim
      (fun e => Or.inl (e.symm ▸ hxu)) (fun e => Or.inr (hsep y hy e))
    exact (hu.union hv).mem_nhds hy'
  have he' : ∀ᶠ z in 𝓝 (p x), z ∈ p '' U ∧ z ∉ s \ {p x} ∧
      ∀ y ∈ p ⁻¹' {z}, y ∈ U ∪ V :=
    (eventually_mem_set.mpr ((ho _ hu).mem_nhds ⟨x, hxu, rfl⟩)).and
      ((eventually_mem_set.mpr ((hs.sdiff (t := {p x})).isClosed.isOpen_compl.mem_nhds
        (fun h => h.2 rfl))).and he)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.mp he'
  obtain ⟨z, hz, zn⟩ := ((eventually_mem_set.mpr (Metric.ball_mem_nhds (p x) hr)).filter_mono
    (nhdsWithin_le_nhds (s := {p x}ᶜ)) |>.and self_mem_nhdsWithin).exists
  obtain ⟨y, hy, ey⟩ := (hr' hz).1
  let g (t : ℝ) := p x + min t 1 • (z - p x)
  have hg : Continuous g := continuous_const.add
    ((continuous_id.min continuous_const).smul continuous_const)
  have hg0 : g 0 = p x := by simp only [g, min_eq_left zero_le_one, zero_smul, add_zero]
  have hg1 : g 1 = z := by simp only [g, min_self, one_smul, add_sub_cancel]
  have hh (t : ℝ) (ht : 0 < t) : g t ∉ s ∧ ∀ w, p w = g t → w ∈ U ∪ V := by
    have hn : g t ≠ p x := by
      rw [show g t = p x + min t 1 • (z - p x) from rfl, add_ne_left]
      exact smul_ne_zero (lt_min ht zero_lt_one).ne' (sub_ne_zero.mpr zn)
    have hball : g t ∈ Metric.ball (p x) r := by
      rw [Metric.mem_ball, dist_eq_norm, show g t = p x + min t 1 • (z - p x) from rfl,
        add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (lt_min ht zero_lt_one).le]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (min_le_right _ _))
        (by rw [← dist_eq_norm]; exact hz)
    exact ⟨fun h => (hr' hball).2.1 ⟨h, hn⟩, (hr' hball).2.2⟩
  let D := Ioi (0 : ℝ)
  let u : D := ⟨1, zero_lt_one⟩
  have : ContractibleSpace D := (convex_Ioi _).contractibleSpace ⟨u.val, u.property⟩
  have : LocallyPathConnectedSpace D := isOpen_Ioi.locallyPathConnectedSpace
  let f : C(D, ℂ) := ⟨fun t => g t, hg.comp continuous_subtypeVal⟩
  obtain ⟨F, ⟨hFu, hF⟩, _⟩ := hc.existsUnique_continuousMap_lifts f (a₀ := u)
    (ey.trans hg1.symm) (fun t => (hh t t.property).1)
  have heF (t : D) : p (F t) = g t := congrFun hF t
  have hsub : Set.range F ⊆ U :=
    isPreconnected_range F.continuous |>.subset_left_of_subset_union hu hv huv
      (by rintro _ ⟨t, rfl⟩; exact (hh t t.property).2 _ (heF t))
      ⟨y, ⟨u, hFu⟩, hy⟩
  refine ⟨F u, ?_, join_of_lift hp x hv hsep g hg hg0 F heF
    (fun t => Set.disjoint_left.mp huv (hsub ⟨t, rfl⟩)) u⟩
  rw [heF]
  exact (hh u u.property).1

end Sheets

end Nyll.ModuliOfCurves.Comparison
