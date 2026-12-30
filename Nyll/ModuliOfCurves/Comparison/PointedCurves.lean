/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.FiniteTypeTests
public import Nyll.ModuliOfCurves.Stacks.BaseChange

/-!
# Betti monodromy on the moduli stack of pointed curves

For each pointed curve over a rational point of a finite type affine
test, loops in the Betti diagram act on the geometric fiber of every
finite étale cover of the stack after base change to the field.
All paths are taken in the strong topology on the test schemes.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace PointedCurves

open StackCovers FiniteTypeTests

variable (B : BigFppfSite.{u}) (hZ : B.Contains integerBase) (g n : ℕ)
  (k : Type u) [NormedField k]

/-- The test schemes, retaining the structural morphisms to the field. -/
abbrev tests : testsOver B hZ g n k ⥤ Over (Spec (.of k)) :=
  CostructuredArrow.toOver (StackCovers.base (Mgn B hZ g n)) (Spec (.of k))

/-- The diagram of fundamental groupoids on the finite type affine tests. -/
abbrev bettiDiagram := diagram (tests B hZ g n k)

/-- Path groupoid in the presentation by families of pointed curves. -/
abbrev pathGroupoid := Paths (bettiDiagram B hZ g n k)

variable [ProperSpace k] [IsAlgClosed k] (d : Tests (tests B hZ g n k))
  (x : (bettiDiagram B hZ g n k).obj d)

/-- The base point for the étale fiber of the stack over the field. -/
abbrev point : Spec (.of k) ⟶ (StackCovers.base (Mgn B hZ g n)).obj d.obj.left :=
  (chartPoint (scheme (tests B hZ g n k)) d x).val

/-- Monodromy into the geometric fundamental group of the stack. The codomain
uses covers on all tests, including those not of finite type over the field. -/
def monodromy : Aut ((toPaths (bettiDiagram B hZ g n k)).obj ⟨d, x⟩) →*
    Aut (fiberOver B hZ g n k d.obj (point B hZ g n k d x)) :=
  FiniteTypeTests.monodromy (tests B hZ g n k) d x

end PointedCurves

end Nyll.ModuliOfCurves.Comparison
