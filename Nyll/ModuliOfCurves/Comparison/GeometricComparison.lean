/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.PointedCurves
public import Nyll.ModuliOfCurves.Comparison.ProfiniteMonodromy

/-!
# The profinite comparison morphism for pointed curves

The geometric fiber group is defined using all cartesian finite étale
covers of the moduli stack. The comparison is constructed before asking
whether every finite local system algebraizes.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open LocalClassFieldTheory
open scoped FintypeCatDiscrete PreGaloisCategory

universe u

namespace PointedCurves

open FiniteTypeTests

variable (B : BigFppfSite.{u}) (hZ : B.Contains integerBase) (g n : ℕ)
  (k : Type u) [NormedField k] [ProperSpace k] [IsAlgClosed k]
  (d : Tests (tests B hZ g n k)) (x : (bettiDiagram B hZ g n k).obj d)

local notation "Q" => tests B hZ g n k

/-- The canonical continuous comparison from the completed Betti group
to the geometric fiber group of the moduli stack. -/
def comparison :
    AbstractProfiniteCompletion (Loops Q d x) →ₜ*
      Aut (fiberOver B hZ g n k d.obj (point B hZ g n k d x)) :=
  completed Q d x

theorem comparison_loop (γ : Loops Q d x) :
    comparison B hZ g n k d x (abstractProfiniteCompletionMapMonoidHom _ γ) =
      monodromy B hZ g n k d x γ :=
  completed_apply Q d x γ

theorem range_comparison :
    Set.range (comparison B hZ g n k d x) = closure (Set.range (monodromy B hZ g n k d x)) :=
  range_completed Q d x

end PointedCurves

end Nyll.ModuliOfCurves.Comparison
