/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Stacks.PointedSpaces
public import StacksFrontier.CategoryTheory.FiberedCategory.ElementsSection

/-!
# The two-fiber of the forgetful morphism

At a scheme-valued point U of the unmarked category, take the total
space of the family over the identity test scheme. Its ordered
configuration space over U represents the two-fiber, including the
chosen identification of the underlying unmarked objects.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Spaces.Family

open CategoryTheory AlgebraicGeometry Markings
open CategoryTheory.PresheafOfCategories (equivalenceOverOfIso)

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Slice

variable (U : BigFppfOver B S hS)
  {r : BigFppfOver B U.left.obj U.left.property ⥤ BigFppfOver B S hS}
  (F : Family r) (he : r = Over.map U.hom) (ι : Type)

/-- The configuration presheaf in the slice, with the given identification
of the base functor. -/
def fiberConfiguration : (BigFppfOver B U.left.obj U.left.property)ᵒᵖ ⥤ Type u :=
  schemeFiber U ((he ▸ F : Family (B := B) (S := S) (hS := hS)
    (Over.map U.hom)).configurations ι)

/-- Sections of the family of configurations classify points of that presheaf. -/
def classificationIso : F.markings ι ≅ fiberConfiguration U F he ι := by
  subst r
  exact sectionsIso U (F.configurations ι)

end Slice

variable (Y : CatFiberedInGroupoids.{u, u, u + 1, u + 1} (BigFppfOver B S hS))
  {r : Y.val.obj ⥤ BigFppfOver B S hS} (F : Family r)
  (hr : r = Y.val.p) (ι : Type) (U : BigFppfOver B S hS)
  (y : BigFppfOver B U.left.obj U.left.property ⥤ Y.val.obj) (hy : y ⋙ Y.val.p = Over.map U.hom)

/-- The configuration space on the family classified by the given point. -/
abbrev atPoint :=
  fiberConfiguration U (F.reindex y) ((congrArg (y ⋙ ·) hr).trans hy) ι

/-- The specific presheaf identified in the two-fiber comparison is algebraic. -/
theorem atPoint_algebraic [Finite ι]
    (hF : ∀ d, IsAlgebraicSpace B S hS (F.total.obj d))
    (hp : ∀ d, Space.IsSeparated B S hS (F.proj.app d)) :
    IsAlgebraicSpace B U.left.obj U.left.property (atPoint Y F hr ι U y hy) :=
  AlgebraicGeometry.isAlgebraicSpace_of_iso B _ _
    (classificationIso U (F.reindex y) ((congrArg (y ⋙ ·) hr).trans hy) ι).symm
    (markings_algebraic Y F hr hF hp ι U y hy)

/-- The comparison is an equivalence over the site of U, not only a
bijection between isomorphism classes of points. -/
def configurationFiberEquivalence :
    StacksRepresentableCFG.EquivalenceOver
      (TwoFibreProductOver.fst (Over.map U.hom) (forget (F.markings ι) ⋙ Y.val.p)
        Y.val.p y (forget (F.markings ι))) (forget (atPoint Y F hr ι U y hy)) := by
  let e : y.op ⋙ F.markings ι ≅ atPoint Y F hr ι U y hy :=
    classificationIso U (F.reindex y) ((congrArg (y ⋙ ·) hr).trans hy) ι
  exact (reindexEquivalence (F.markings ι) hy).trans
    (equivalenceOverOfIso e)

end Nyll.ModuliOfCurves.Spaces.Family
