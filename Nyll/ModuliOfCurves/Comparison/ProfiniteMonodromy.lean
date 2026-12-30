/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.FiniteTypeTests
public import Nyll.ProCGroups.Completion.Abstract

/-!
# Profinite continuation without Riemann existence

The action on all algebraic covers extends from ordinary loops to
their full profinite completion. Its image is exactly the closure
of the image of ordinary monodromy.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open LocalClassFieldTheory
open scoped FintypeCatDiscrete PreGaloisCategory

universe u v w

namespace FiniteTypeTests

variable {D : Type w} [Category.{v} D]
  {k : Type u} [NormedField k] [ProperSpace k] [IsAlgClosed k]
  (q : D ⥤ Over (Spec (.of k))) (d : Tests q) (x : (diagram q).obj d)

/-- The discrete group of loops based at the given chart point. -/
abbrev Loops := Aut ((toPaths (diagram q)).obj ⟨d, x⟩)

/-- Étale fiber functor evaluated on all tests. -/
abbrev algebraicFiber := Cover.fiber (base q) d.obj (chartPoint (scheme q) d x).val

/-- Monodromy regarded as a continuous homomorphism from the discrete source. -/
def fromDiscrete : AbstractProfiniteSource (Loops q d x) →ₜ* Aut (algebraicFiber q d x) where
  toMonoidHom := (monodromy q d x).comp (AbstractProfiniteSource.mulEquiv _).toMonoidHom
  continuous_toFun := continuous_of_discreteTopology

/-- The canonical profinite comparison map, before any equivalence theorem. -/
def completed :
    AbstractProfiniteCompletion (Loops q d x) →ₜ* Aut (algebraicFiber q d x) :=
  abstractProfiniteCompletionLift (Loops q d x)
    (ProfiniteGrp.of (Aut (algebraicFiber q d x))) (fromDiscrete q d x)

theorem completed_apply (γ : Loops q d x) :
    completed q d x (abstractProfiniteCompletionMapMonoidHom _ γ) = monodromy q d x γ :=
  abstractProfiniteCompletionLift_class (Loops q d x)
    (ProfiniteGrp.of (Aut (algebraicFiber q d x))) (fromDiscrete q d x) ⟨γ⟩

theorem range_completed :
    Set.range (completed q d x) = closure (Set.range (monodromy q d x)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨g, rfl⟩
    refine (abstractProfiniteCompletionClass_denseRange (Loops q d x)).induction_on
      (p := fun a => completed q d x a ∈ closure (Set.range (monodromy q d x))) g
      (isClosed_closure.preimage (completed q d x).continuous) ?_
    intro γ
    exact subset_closure ⟨γ.val, (completed_apply q d x γ.val).symm⟩
  · apply closure_minimal _ (isCompact_range (completed q d x).continuous).isClosed
    rintro _ ⟨γ, rfl⟩
    exact ⟨_, completed_apply q d x γ⟩

end FiniteTypeTests

end Nyll.ModuliOfCurves.Comparison
