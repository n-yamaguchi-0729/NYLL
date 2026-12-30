/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# The space of smooth metrics on a surface

A metric is recorded by its squared norm on the tangent bundle. Fiber by
fiber this must be a positive definite quadratic form. We use compact-open
convergence on the tangent bundle. The convex contraction works without
a choice of coordinates or any uniformization theorem.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.MappingClass

open scoped Manifold ContDiff

universe u

/-- Real coordinate plane for a surface without boundary. -/
abbrev Plane := ℝ × ℝ

/-- The real smooth model on the plane. -/
abbrev model := 𝓘(ℝ, Plane)

variable (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold model ∞ X]

/-- Smooth functions on the tangent bundle which are squared norms of
Riemannian metrics. -/
def metricSet : Set C(TangentBundle model X, ℝ) :=
  {q | ContMDiff (model.prod model) 𝓘(ℝ) ∞ q ∧ ∀ x : X,
    ∃ A : QuadraticForm ℝ (TangentSpace model x), A.PosDef ∧ ∀ v, q ⟨x, v⟩ = A v}

/-- The parameter space of metrics, with the induced compact-open topology. -/
abbrev Metrics := ↥(metricSet X)

theorem convex_metrics : Convex ℝ (metricSet X) := by
  rintro q ⟨hq, hA⟩ r ⟨hr, hB⟩ a b ha hb hab
  have hc (u : ℝ) : ContMDiff (model.prod model) 𝓘(ℝ) ∞
      (fun _ : TangentBundle model X => u) := contMDiff_const
  refine ⟨((hc a).smul hq).add ((hc b).smul hr), fun x => ?_⟩
  obtain ⟨A, hA, he⟩ := hA x
  obtain ⟨B, hB, hf⟩ := hB x
  refine ⟨a • A + b • B, ?_, fun v => ?_⟩
  · intro v hv
    change 0 < a * A v + b * B v
    rcases ha.eq_or_lt with h | h
    · subst a
      rw [zero_add] at hab
      rw [hab, zero_mul, zero_add, one_mul]
      exact hB v hv
    · exact add_pos_of_pos_of_nonneg (mul_pos h (hA v hv)) (mul_nonneg hb (hB.nonneg v))
  · change a * q ⟨x, v⟩ + b * r ⟨x, v⟩ = a * A v + b * B v
    rw [he, hf]

theorem metrics_contractible (q : Metrics X) : ContractibleSpace (Metrics X) :=
  (convex_metrics X).contractibleSpace ⟨q.val, q.property⟩

end Nyll.ModuliOfCurves.MappingClass
