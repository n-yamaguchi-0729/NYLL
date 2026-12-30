/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.MappingClass.Conformal
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Existence of base metrics for closed surfaces

A finite partition of unity gives a positive definite quadratic form
from the coordinate expressions on tangent trivializations. This makes
the path calculation available without choosing a metric in advance.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.MappingClass

open CategoryTheory Bundle FiberBundle Set Filter
open scoped Manifold ContDiff Topology

universe u v

private def euclidean : QuadraticForm ℝ Plane :=
  let p := LinearMap.fst ℝ ℝ ℝ
  let q := LinearMap.snd ℝ ℝ ℝ
  QuadraticMap.linMulLin p p + QuadraticMap.linMulLin q q

private theorem euclidean_pos : euclidean.PosDef := by
  rintro ⟨a, b⟩ hv
  change 0 < a * a + b * b
  by_cases ha : a = 0
  · have hb : b ≠ 0 := fun h => hv (Prod.ext ha h)
    exact add_pos_of_nonneg_of_pos (mul_self_nonneg a) (mul_self_pos.mpr hb)
  exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr ha) (mul_self_nonneg b)

private theorem euclidean_smooth : ContMDiff model 𝓘(ℝ) ∞ euclidean := by
  have h : ContDiff ℝ ∞ (fun v : Plane => v.1 * v.1 + v.2 * v.2) :=
    (contDiff_fst.mul contDiff_fst).add (contDiff_snd.mul contDiff_snd)
  exact h.contMDiff

variable {X : Type u} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold model ∞ X]

private abbrev frame (x : X) := trivializationAt Plane (TangentSpace model (M := X)) x

private theorem weight_smooth (i : X) {f : X → ℝ} (hf : ContMDiff model 𝓘(ℝ) ∞ f)
    (hs : tsupport f ⊆ (frame i).baseSet) :
    ContMDiff (model.prod model) 𝓘(ℝ) ∞
      (fun v : TangentBundle model X => f v.proj * euclidean (frame i v).2) := by
  intro v
  by_cases hv : v.proj ∈ tsupport f
  · have h : ContMDiffAt (model.prod model) (model.prod model) ∞ (frame i) v :=
      (frame i).contMDiffAt ((frame i).mem_source.mpr (hs hv))
    exact ((hf.comp smooth_projection).contMDiffAt).smul (euclidean_smooth.contMDiffAt.comp v h.snd)
  refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
  have he : ∀ᶠ w : TangentBundle model X in 𝓝 v, w.proj ∉ tsupport f :=
    smooth_projection.continuous.continuousAt (isClosed_tsupport f |>.isOpen_compl.mem_nhds hv)
  filter_upwards [he] with w hw
  exact (congrArg (· * _) (image_eq_zero_of_notMem_tsupport hw)).trans (zero_mul _)

private def fromCharts {ι : Type u} [Fintype ι] (c : ι → X)
    (ρ : SmoothPartitionOfUnity ι model X univ)
    (hρ : ρ.IsSubordinate (fun i => (frame (c i)).baseSet)) : Metrics X := by
  let q (w : TangentBundle model X) : ℝ :=
    ∑ i, ρ i w.proj * euclidean (frame (c i) w).2
  have hq : ContMDiff (model.prod model) 𝓘(ℝ) ∞ q :=
    ContMDiff.sum fun i _ => weight_smooth (c i) (ρ i).contMDiff (hρ i)
  refine ⟨⟨q, hq.continuous⟩, hq, fun x => ?_⟩
  let A (i : ι) : QuadraticForm ℝ (TangentSpace model x) :=
    ρ i x • euclidean.comp ((frame (c i)).linearMapAt ℝ x)
  refine ⟨∑ i, A i, ?_, fun w => ?_⟩
  · intro w hw
    rw [sum_apply]
    obtain ⟨j, hj⟩ := ρ.exists_pos_of_mem (mem_univ x)
    have hx := hρ j (subset_tsupport _ hj.ne')
    refine Finset.sum_pos' (fun i _ => mul_nonneg (ρ.nonneg i x)
      (euclidean_pos.nonneg ((frame (c i)).linearMapAt ℝ x w))) ?_
    refine ⟨j, Finset.mem_univ _, mul_pos hj (euclidean_pos _ ?_)⟩
    rw [(frame (c j)).linearMapAt_def_of_mem (R := ℝ) hx]
    let e := (frame (c j)).linearEquivAt ℝ x hx
    exact fun h => hw (e.injective (h.trans e.map_zero.symm))
  · change (∑ i, ρ i x * euclidean (frame (c i) ⟨x, w⟩).2) = (∑ i, A i) w
    rw [sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = ρ i x * euclidean ((frame (c i)).linearMapAt ℝ x w)
    by_cases h : ρ i x = 0
    · rw [h, zero_mul, zero_mul]
    rw [(frame (c i)).linearMapAt_def_of_mem (R := ℝ) (hρ i (subset_tsupport _ h))]
    rfl

variable (X) [T2Space X] [CompactSpace X]

/-- A smooth closed surface admits a base metric. -/
theorem metrics_nonempty : Nonempty (Metrics X) := by
  let U (x : X) := (frame x).baseSet
  have ho (x : X) : IsOpen (U x) := (frame x).open_baseSet
  have hc : (univ : Set X) ⊆ ⋃ i, U i :=
    fun x _ => mem_iUnion_of_mem x (mem_baseSet_trivializationAt _ _ x)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U ho hc
  have h : (univ : Set X) ⊆ ⋃ i : ↥s, U i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hi, hxi⟩ := mem_iUnion.mp hi
    exact mem_iUnion_of_mem (⟨i, hi⟩ : ↥s) hxi
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate model isClosed_univ
    (fun i : ↥s => U i) (fun i => ho i) h
  exact ⟨fromCharts (fun i : ↥s => (i : X)) ρ hρ⟩

/-- The marking functor is an equivalence for every smooth closed surface. -/
theorem closedSurface_equivalence {ι : Type v} (m : ι ↪ X) :
    (pathClass m).IsEquivalence :=
  pathClass_equivalence m (metrics_nonempty X).some

end Nyll.ModuliOfCurves.MappingClass
