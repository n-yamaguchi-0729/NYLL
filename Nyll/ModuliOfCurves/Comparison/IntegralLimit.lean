/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Limits of field-valued points along integral extensions

For a monic relation the coefficients remain bounded near the base
point. Cauchy's bound puts the values of every integral element in
a compact ball. An ultrafilter therefore has simultaneous limits on
all the elements, and these limits preserve the ring operations.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open Filter Polynomial
open scoped Topology NNReal

universe u v w

variable {k : Type u} [NormedField k]
  {R : Type v} [CommRing R] {S : Type w} [CommRing S]
  {ι : Type*} (φ : R →+* S) (b : R →+* k)
  (σ : ι → S →+* k) (l : Ultrafilter ι)
  (hb : ∀ r : R, Tendsto (fun i => σ i (φ r)) l (𝓝 (b r)))

include hb

/-- The image of one integral element is bounded on a set belonging to the filter. -/
theorem bounded_of_integral {a : S} (ha : φ.IsIntegralElem a) :
    ∃ M : ℝ, ∀ᶠ i in l, σ i a ∈ Metric.closedBall (0 : k) M := by
  obtain ⟨p, hp, he⟩ := ha
  let J := Finset.range p.natDegree
  let B := J.sup (fun n => ‖b (p.coeff n)‖₊)
  have hev : ∀ᶠ i in l, ∀ n ∈ J, ‖σ i (φ (p.coeff n))‖₊ ≤ B + 1 := by
    refine (eventually_all_finset J).mpr fun n hn => ?_
    have h : ‖b (p.coeff n)‖₊ ≤ B := Finset.le_sup (f := fun j => ‖b (p.coeff j)‖₊) hn
    exact (((continuous_nnNorm.tendsto _).comp (hb (p.coeff n))).eventually
      (gt_mem_nhds (h.trans_lt (lt_add_one B)))).mono (fun _ e => e.le)
  refine ⟨((B + 1 + 1 : ℝ≥0) : ℝ), ?_⟩
  filter_upwards [hev] with i hi
  let f := (σ i).comp φ
  have hroot : (p.map f).IsRoot (σ i a) := by
    rw [IsRoot.def, ← eval₂_eq_eval_map, ← hom_eval₂, he, map_zero]
  have hnorm := IsRoot.norm_lt_cauchyBound (hp.map f).ne_zero hroot
  have hs : (Finset.range (p.map f).natDegree).sup
      (fun n => ‖(p.map f).coeff n‖₊) ≤ B + 1 := by
    apply Finset.sup_le
    intro n hn
    rw [coeff_map]
    exact hi n (Finset.mem_range.mpr <|
      (Finset.mem_range.mp hn).trans_le natDegree_map_le)
  rw [cauchyBound, (hp.map f).leadingCoeff, nnNorm_one, div_one] at hnorm
  rw [Metric.mem_closedBall, dist_zero_right]
  exact_mod_cast (hnorm.le.trans (add_le_add_left hs 1))

/-- An ultrafilter above a convergent family of base points has a limit
above that same point for every integral algebra. -/
theorem limit_of_integral [ProperSpace k] (hφ : φ.IsIntegral) :
    ∃ e : S →+* k, e.comp φ = b ∧ ∀ a, Tendsto (fun i => σ i a) l (𝓝 (e a)) := by
  have hlim (a : S) : ∃ z, Tendsto (fun i => σ i a) l (𝓝 z) := by
    obtain ⟨M, hM⟩ := bounded_of_integral φ b σ l hb (hφ a)
    obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : k) M).ultrafilter_le_nhds'
      (Ultrafilter.map (fun i => σ i a) l) hM
    exact ⟨z, hz⟩
  choose f hf using hlim
  let e : S →+* k :=
    { toFun := f
      map_zero' := tendsto_nhds_unique (hf 0) (by simpa only [map_zero] using
        (tendsto_const_nhds (x := (0 : k)) (f := (l : Filter ι))))
      map_one' := tendsto_nhds_unique (hf 1) (by simpa only [map_one] using
        (tendsto_const_nhds (x := (1 : k)) (f := (l : Filter ι))))
      map_add' := fun x y => tendsto_nhds_unique (hf (x + y))
        (by simpa only [map_add] using (hf x).add (hf y))
      map_mul' := fun x y => tendsto_nhds_unique (hf (x * y))
        (by simpa only [map_mul] using (hf x).mul (hf y)) }
  exact ⟨e, RingHom.ext (fun r => tendsto_nhds_unique (hf (φ r)) (hb r)), hf⟩

end Nyll.ModuliOfCurves.Comparison
