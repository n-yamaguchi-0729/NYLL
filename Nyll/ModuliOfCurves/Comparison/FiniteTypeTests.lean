/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.AffineCharts
public import Nyll.ModuliOfCurves.Covers.Equivalence
public import StacksFrontier.AlgebraicGeometry.Properties.Noetherian
public import StacksFrontier.Topology.Noetherian.LocallyConnected

/-!
# Algebraic monodromy from the affine finite type tests

We take paths only on the tests of finite type, then restrict algebraic
covers on all tests. An arbitrary test over an algebraically closed field
need not have a rational point. The induced map on automorphism groups
requires neither a comparison theorem nor any hypothesis on descent.
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v w

namespace FiniteTypeTests

variable {k : Type u} [Field k] {D : Type w} [Category.{v} D]
  (r : D ⥤ Over (Spec (.of k)))

/-- The tests with affine schemes of finite type over the field. -/
def good : ObjectProperty D := fun d => IsAffine (r.obj d).left ∧ LocallyOfFiniteType (r.obj d).hom

/-- The full subcategory of these tests. -/
abbrev Tests := (good r).FullSubcategory

/-- The chart map on the restricted diagram. -/
abbrev scheme := (good r).ι ⋙ r

/-- The underlying schemes on all the tests. -/
abbrev base := r ⋙ Over.forget _

instance affine (a : Tests r) : IsAffine ((scheme r).obj a).left := a.property.1

instance locallyConnected (a : Tests r) : LocallyConnectedSpace ((scheme r).obj a).left := by
  have : LocallyOfFiniteType ((scheme r).obj a).hom := a.property.2
  have : IsLocallyNoetherian ((scheme r).obj a).left :=
    LocallyOfFiniteType.isLocallyNoetherian ((scheme r).obj a).hom
  exact TopologicalSpace.IsLocallyNoetherianSpace.locallyConnectedSpace _
    (isLocallyNoetherianSpace_of_isLocallyNoetherian _)

section Field

variable {K : Type u} [NormedField K] [ProperSpace K] [IsAlgClosed K]
  (q : D ⥤ Over (Spec (.of K)))

/-- The Betti path diagram on affine finite type tests. -/
abbrev diagram := charts (scheme q)

/-- The transport is restricted to the tests on which comparison can apply. -/
abbrev betti : Transport ((good q).ι ⋙ base q) (diagram q) K :=
  affineTransport (scheme q)

variable (d : Tests q) (x : (diagram q).obj d)

/-- A path loop acts on the fiber of every algebraic cover of the full diagram. -/
def monodromy : Aut ((toPaths (diagram q)).obj ⟨d, x⟩) →*
    Aut (Cover.fiber (base q) d.obj (chartPoint (scheme q) d x).val) :=
  (Cover.map (base q) (good q).ι d (chartPoint (scheme q) d x).val).toMonoidHom.comp
    ((betti q).loopMap (toPaths (diagram q)) d x)

end Field

end FiniteTypeTests

end Nyll.ModuliOfCurves.Comparison
