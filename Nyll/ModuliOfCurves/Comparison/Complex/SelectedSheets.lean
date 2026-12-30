/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Local enumeration of the sheets in a path component
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open Filter Set

open scoped Topology

universe u

namespace Sheets

variable {E : Type u} [TopologicalSpace E] (p : E → ℂ) (a : E)

/-- The part of a fiber belonging to a prescribed path component of the total space. -/
def atPoint (t : ℂ) : Set E := {x | p x = t ∧ Joined a x}

/-- Near a regular value these parts of the fibers admit a single
indexing set and continuous enumerations. No local connectivity of the
total space away from this neighborhood is needed. -/
theorem enumerate (t : ℂ) (ht : IsEvenlyCovered p t (p ⁻¹' {t}))
    (hf : (p ⁻¹' {t}).Finite) :
    ∃ (I : Type u) (_ : Finite I) (e : I → ℂ → E),
      (∀ i, ContinuousAt (e i) t) ∧
      ∀ᶠ z in 𝓝 t, ∃ h : I ≃ atPoint p a z, ∀ i, (h i).val = e i z := by
  classical
  obtain ⟨_, U, hu, hU, _, H, hH⟩ := ht
  let J := p ⁻¹' {t}
  let f (i : J) (z : ℂ) : E := if h : z ∈ U then (H.symm (⟨z, h⟩, i)).val else a
  have hval (i : J) (z : ℂ) (hz : z ∈ U) :
      f i z = (H.symm (⟨z, hz⟩, i)).val := dite_eq_left hz
  have hc (i : J) : ContinuousOn (f i) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : U.domRestrict (f i) = (fun z : U => (H.symm (z, i)).val) :=
      funext fun z => hval i _ z.property
    rw [he]
    exact (H.symm.continuous.comp (continuous_id.prodMk continuous_const)).subtypeVal
  let I := {i : J // Joined a (f i t)}
  have : Finite J := hf.to_subtype
  refine ⟨I, inferInstance, fun i => f i.val,
    fun i => (hc i.val).continuousAt (hU.mem_nhds hu), ?_⟩
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hu)
  filter_upwards [Metric.ball_mem_nhds t hr] with z hz
  have hj : JoinedIn U t z :=
    ((convex_ball t r).isPathConnected ⟨t, Metric.mem_ball_self hr⟩
      |>.joinedIn t (Metric.mem_ball_self hr) z hz).mono hrU
  have hzU := hj.target_mem
  have conn (i : J) : Joined (f i t) (f i z) := (hj.map (hc i)).joined
  have hp (i : J) : p (f i z) = z := by
    rw [hval i z hzU, ← hH, H.apply_symm_apply]
  let g : I → atPoint p a z := fun i => ⟨f i.val z, hp i.val, i.property.trans (conn i.val)⟩
  have hg : Function.Bijective g := by
    constructor
    · intro i j h
      have e : f i.val z = f j.val z := congrArg Subtype.val h
      rw [hval i.val z hzU, hval j.val z hzU] at e
      exact Subtype.ext (congrArg Prod.snd (H.symm.injective (Subtype.ext e)))
    · intro x
      let y : p ⁻¹' U := ⟨x.val, show p x.val ∈ U from x.property.1.symm ▸ hzU⟩
      let i : J := (H y).2
      have he : (⟨z, hzU⟩, i) = H y :=
        Prod.ext (Subtype.ext ((hH y).trans x.property.1).symm) rfl
      have hm : f i z = x.val := by
        rw [hval i z hzU, he, H.symm_apply_apply]
      have hi : Joined a (f i t) := x.property.2.trans (by rw [← hm]; exact (conn i).symm)
      exact ⟨⟨i, hi⟩, Subtype.ext hm⟩
  exact ⟨Equiv.ofBijective g hg, fun _ => rfl⟩

/-- The number of sheets in a path component is constant off the
exceptional fibers of a finite branched covering of the plane. -/
theorem card_eq {s : Set ℂ} (hs : s.Finite) (hc : IsCoveringMapOn p sᶜ)
    (hf : ∀ t : ℂ, (p ⁻¹' {t}).Finite) {z t : ℂ} (hz : z ∉ s) (ht : t ∉ s) :
    Nat.card (atPoint p a z) = Nat.card (atPoint p a t) := by
  have hr : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  have : PreconnectedSpace ↥(sᶜ) := isPreconnected_iff_preconnectedSpace.mp
    (hs.countable.isConnected_compl_of_one_lt_rank hr).isPreconnected
  let g : ↥(sᶜ) → ℕ := fun x => Nat.card (atPoint p a x.val)
  have hl : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨I, _, e, _, he⟩ := enumerate p a x.val (hc _ x.property) (hf x.val)
    obtain ⟨i, _⟩ := he.self_of_nhds
    filter_upwards [(continuous_subtypeVal.tendsto x).eventually he] with y hy
    obtain ⟨j, _⟩ := hy
    exact Nat.card_congr (j.symm.trans i)
  exact hl.apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨t, ht⟩

end Sheets

end Nyll.ModuliOfCurves.Comparison
