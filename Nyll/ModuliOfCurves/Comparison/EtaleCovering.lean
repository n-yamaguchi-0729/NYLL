/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Properness
public import Nyll.ModuliOfCurves.Comparison.LocalInjectivity
public import Nyll.ModuliOfCurves.Comparison.FiniteCovering
public import Nyll.ModuliOfCurves.Comparison.FiberCard
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# Finite étale schemes give topological covering spaces

Over a proper algebraically closed normed field, a finite étale morphism
over an affine scheme with locally connected Zariski space gives a
covering in the strong topology, with its actual geometric fibers.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Point

variable {k : Type u} [NormedField k] [ProperSpace k] [IsAlgClosed k]
  {X Y : Scheme.{u}} {r : X ⟶ Spec (.of k)} {s : Y ⟶ Spec (.of k)}
  [IsAffine X] [LocallyConnectedSpace X] [IsAffine Y] [LocallyConnectedSpace Y]

/-- Finite étale morphisms induce covering maps in the strong topology. -/
theorem covering (r : X ⟶ Spec (.of k)) (A : FiniteEtale X) :
    IsCoveringMap (project r A) := by
  let f : A.left ⟶ X := A.hom
  have : IsFinite f := A.prop.toIsFinite
  have : Etale f := A.prop.toEtale
  have : IsAffine A.left := isAffine_of_isAffineHom f
  exact covering_of_finite_fibers (p := push f (s := r) rfl)
    (continuous_push f _) (properMap r f).isClosedMap (locallyInjective r f)
    (finite_fiber A) fun x => (card_eventually_eq A x).mono (fun _ h => h.le)

end Point

end Nyll.ModuliOfCurves.Comparison
