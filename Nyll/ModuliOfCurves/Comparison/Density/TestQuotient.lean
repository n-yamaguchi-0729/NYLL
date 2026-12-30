/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Density.LoopDensity
public import Nyll.ModuliOfCurves.Comparison.Complex.Full
public import Nyll.ModuliOfCurves.Comparison.ProfiniteMonodromy

/-!
# The profinite quotient seen by finite type complex tests
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open LocalClassFieldTheory
open scoped FintypeCatDiscrete PreGaloisCategory

universe v w

namespace FiniteTypeTests

variable {D : Type w} [Category.{v} D] (q : D ⥤ Over (Spec (.of ℂ)))
    (d : Tests q) (x : (diagram q).obj d)

local notation "L" => toPaths (diagram q)
local notation "z" => chartPoint (scheme q) d x

/-- Evaluation of cartesian covers defined on the finite type tests. -/
abbrev testFiber := Cover.fiber ((good q).ι ⋙ base q) d (z).val

/-- Every action on finitely many algebraic fibers over the tests coming
from an automorphism of the fiber functor is realized by one loop. -/
theorem testMonodromy_dense :
    DenseRange ((betti q).loopMap L d x) :=
  (betti q).loopMap_dense_of_full L d x

/-- The test action with the discrete topology on the source group. -/
def testAction :
    AbstractProfiniteSource (Loops q d x) →ₜ* Aut (testFiber q d x) where
  toMonoidHom := ((betti q).loopMap L d x).comp (AbstractProfiniteSource.mulEquiv _).toMonoidHom
  continuous_toFun := continuous_of_discreteTopology

/-- Completion of the loop action before restricting the fiber
automorphisms to covers defined on arbitrary tests. -/
def testComparison :
    AbstractProfiniteCompletion (Loops q d x) →ₜ* Aut (testFiber q d x) :=
  abstractProfiniteCompletionLift (Loops q d x) (ProfiniteGrp.of (Aut (testFiber q d x)))
    (testAction q d x)

theorem testComparison_loop (γ : Loops q d x) :
    testComparison q d x (abstractProfiniteCompletionMapMonoidHom _ γ) =
      (betti q).loopMap L d x γ :=
  abstractProfiniteCompletionLift_class (Loops q d x)
    (ProfiniteGrp.of (Aut (testFiber q d x)))
    (testAction q d x) ⟨γ⟩

/-- Surjectivity holds without a connectedness or a comparison hypothesis. -/
theorem testComparison_surjective : Function.Surjective (testComparison q d x) := by
  intro σ
  refine closure_minimal (t := Set.range (testComparison q d x)) ?_
    (isCompact_range (testComparison q d x).continuous).isClosed (testMonodromy_dense q d x σ)
  rintro _ ⟨γ, rfl⟩
  exact ⟨_, testComparison_loop q d x γ⟩

/-- Passage to arbitrary tests is exactly the homomorphism induced
by restriction of algebraic covers. -/
theorem completed_eq :
    completed q d x =
      (Cover.map (base q) (good q).ι d (z).val).comp (testComparison q d x) := by
  apply ContinuousMonoidHom.ext
  intro g
  refine (abstractProfiniteCompletionClass_denseRange (Loops q d x)).induction_on g
    (isClosed_eq (completed q d x).continuous
      ((Cover.map (base q) (good q).ι d (z).val).comp (testComparison q d x)).continuous) ?_
  intro γ
  exact (completed_apply q d x γ.val).trans
    (congrArg (Cover.map (base q) (good q).ι d (z).val) (testComparison_loop q d x γ.val).symm)

theorem range_completed_eq :
    Set.range (completed q d x) = Set.range (Cover.map (base q) (good q).ι d (z).val) := by
  rw [completed_eq]
  change Set.range (Cover.map (base q) (good q).ι d (z).val ∘ testComparison q d x) = _
  rw [Set.range_comp, (testComparison_surjective q d x).range_eq, Set.image_univ]

/-- Fullness of restriction on arrows of algebraic covers suffices for
surjectivity on the group defined using all tests. -/
theorem completed_surjective_of_full [(Cover.restrict (base q) (good q).ι).Full] :
    Function.Surjective (completed q d x) := by
  let J := Cover.restrict (base q) (good q).ι
  let H := (J ⋙ (betti q).coverFunctor) ⋙ (restrictPaths L).inv
  let a : Grothendieck (diagram q) := ⟨d, x⟩
  let t : H ⋙ Orbifold.fiber.{0} ((L).obj a) ≅ algebraicFiber q d x :=
    Functor.isoWhiskerLeft (J ⋙ (betti q).coverFunctor) (extensionFiber L a)
  have h : DenseRange (monodromy q d x) := by
    apply FiberAction.dense_of_full H ((L).obj a) t
    intro γ X u
    exact extensionFiber_apply L a ((betti q).coverFunctor.obj (J.obj X)) γ u
  exact Set.range_eq_univ.mp ((range_completed q d x).trans h.closure_range)

end FiniteTypeTests

end Nyll.ModuliOfCurves.Comparison
