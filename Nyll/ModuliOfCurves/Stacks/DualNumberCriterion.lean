/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.Morphisms.Unramified.Properties
public import StacksFrontier.AlgebraicGeometry.Variety.SeparatingPointsTangentVectors.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.Tangent.RationalPoint
public import StacksFrontier.AlgebraicGeometry.Variety.Tangent.Unramified

/-!
# A dual number test on a chart of an automorphism space

The scheme need not itself be a group. This allows the criterion to be
used on an étale chart of the stabilizer of a marked object.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves

open CategoryTheory AlgebraicGeometry IsLocalRing TopologicalSpace

universe u

/-- Over an algebraically closed field, a locally finite type scheme is unramified if
dual number points with the same reduction agree. It suffices to test closed points
because the scheme is Jacobson. -/
theorem unramified_of_dualNumber_ext {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (hext : ∀ a b : Spec (.of (DualNumber k)) ⟶ X, a ≫ p = dualNumberToBase k →
      b ≫ p = dualNumberToBase k →
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ a =
        Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) ≫ b → a = b) :
    Unramified p := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  refine (unramified_iff_locallyOfFiniteType_and_formallyUnramified p).mpr
    ⟨inferInstance, formallyUnramified_of_unramifiedAt_closedPoints p fun x hx => ?_⟩
  have h := dottedTangentArrowEquivDualNumberPoints p (pointOfClosedPoint p x hx)
    (pointOfClosedPoint_comp p x hx)
  rw [← pointOfClosedPoint_apply p x hx (closedPoint k),
    ← subsingleton_dottedTangentArrow_iff_unramifiedAt, h.subsingleton_congr]
  exact ⟨fun a b => Subtype.ext (hext a.val b.val a.property.1 b.property.1
    (a.property.2.trans b.property.2.symm))⟩

end Nyll.ModuliOfCurves
