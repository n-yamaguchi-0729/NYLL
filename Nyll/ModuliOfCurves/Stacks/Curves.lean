/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Stacks.PointedSpaces
public import StacksFrontier.AlgebraicGeometry.Quot.CurvesSmallModel

/-!
# Ordered sections on the Stacks Project category of curves

The universal family here uses the original algebraic spaces of Tag 0D4Z.
The small-hom model allows any morphism to the unmarked category, in
particular the inclusion of a locus of smooth curves. We impose only
pairwise disjointness of the sections. On singular curves this is not the
condition for a stable pointed curve.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Curves

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry

universe u w

variable (B : BigFppfSite.{u}) (hZ : B.Contains integerBase)

/-- The total spaces of the Stacks Project families, with their actual morphisms. -/
def totalSpaces :
    CurveFamily B hZ ⥤ ((BigFppfOver B integerBase hZ)ᵒᵖ ⥤ Type u) where
  obj X := X.total.obj
  map f := f.totalMap.hom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The tautological cartesian family on the category of curves. -/
def universal : Spaces.Family (curvesProjectionOver B hZ) where
  total := totalSpaces B hZ
  proj :=
    { app := fun X => X.toBase.hom
      naturality := fun _ _ f =>
        (AlgebraicSpaces.isPullback_hom B integerBase hZ f.cartesian).w }
  cartesian f := AlgebraicSpaces.isPullback_hom B integerBase hZ f.cartesian

variable {B hZ}
  {Y : CatFiberedInGroupoids.{u, u, u + 1, u + 1} (BigFppfOver B integerBase hZ)}
  (a : Y ⟶ curvesSmall B hZ)

/-- Read the curve attached to an object using the small-hom comparison over the site. -/
def underlying : Y.val.obj ⥤ CurveFamily B hZ :=
  a.hom.toFunctor ⋙ (curvesSmallEquivalenceOver B hZ).toEquivalence.inverse

theorem underlying_over : underlying a ⋙ curvesProjectionOver B hZ = Y.val.p := by
  have h : (curvesSmallEquivalenceOver B hZ).toEquivalence.inverse ⋙
      curvesProjectionOver B hZ = (curvesSmall B hZ).val.p :=
    (curvesSmallEquivalenceOver B hZ).inv.w
  exact (congrArg (a.hom.toFunctor ⋙ ·) h).trans a.hom.w

/-- The algebraic space family classified by the given morphism. -/
abbrev family := (universal B hZ).reindex (underlying a)

/-- The category of objects of Y with disjoint ordered sections of the classified curve. -/
abbrev pointed (ι : Type) := Markings.total Y ((family a).markings ι)

/-- Forget all the new labels. -/
abbrev forget (ι : Type) : pointed a ι ⟶ Y := Markings.projection Y ((family a).markings ι)

/-- The forgetful morphism is representable for any family classified by a map
to the small model of curves, without a scheme hypothesis on the total spaces. -/
theorem forget_representable (ι : Type) [Finite ι] :
    Stack.IsRepresentableByAlgebraicSpaces B integerBase hZ (forget a ι).hom :=
  Spaces.Family.projection_representable Y (family a) (underlying_over a)
    (fun d => ((underlying a).obj d).total.property)
    (fun d => ((underlying a).obj d).proper.1) ι

/-- In particular, every DM locus of curves acquires disjoint ordered
sections without losing the Deligne–Mumford property. -/
theorem pointed_isDM (ι : Type) [Finite ι]
    (hY : Stack.IsDeligneMumfordStack.{u, w} B integerBase hZ Y.val) :
    Stack.IsDeligneMumfordStack.{u, w} B integerBase hZ (pointed a ι).val :=
  dm_of_representable B integerBase hZ (forget a ι) (forget_representable a ι) hY

end Nyll.ModuliOfCurves.Curves
