/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Stacks.Reindex
public import Nyll.ModuliOfCurves.Stacks.Representable
public import StacksFrontier.CategoryTheory.FiberedCategory.PresheafElementsEquivalence
public import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.EquivalenceOverComp
public import StacksFrontier.AlgebraicGeometry.Spaces.Category

/-!
# The forgetful morphism for families with markings

We construct the category of marked objects over the big fppf site. To
establish representability by algebraic spaces it suffices to give the
presheaf of markings over each test scheme a representing scheme. The
2-fiber comparison used here is over that scheme.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Markings

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry
open CategoryTheory.PresheafOfCategories

universe u w

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (Y : CatFiberedInGroupoids.{u, u, u + 1, u + 1} (BigFppfOver B S hS))
  (M : Y.val.objᵒᵖ ⥤ Type u)

/-- The category of marked objects fibred in groupoids over the original site. -/
def total : CatFiberedInGroupoids.{u, u, u + 1, u + 1} (BigFppfOver B S hS) :=
  CatFiberedInGroupoids.mk (BasedCategory.ofFunctor (forget M ⋙ Y.val.p))
    (Functor.IsFiberedInGroupoids.comp _ _
      (isFiberedInSetoids_discreteProjection M).isFiberedInGroupoids
      Y.isFiberedInGroupoids)

/-- The morphism to the unmarked category, over the same base. -/
def projection : total Y M ⟶ Y :=
  InducedBicategory.mkHom (show (total Y M).val ⥤ᵇ Y.val from ⟨forget M, rfl⟩)

/-- The test for scheme-valued points uses only the set-valued markings and
their restriction maps. The comparison is a natural family of bijections. -/
def RepresentedOnSchemes : Prop :=
  ∀ (U : BigFppfOver B S hS)
    (y : BigFppfOver B U.left.obj U.left.property ⥤ Y.val.obj),
    y ⋙ Y.val.p = Over.map U.hom →
      ∃ V : BigFppfOver B U.left.obj U.left.property,
        Nonempty (PointwiseEquiv (y.op ⋙ M) (yoneda.obj V))

/-- The representing scheme also represents the actual 2-fiber product. -/
theorem projection_representable (h : RepresentedOnSchemes Y M) :
    Stack.IsRepresentableByAlgebraicSpaces B S hS (projection Y M).hom := by
  intro U _ _ y hy
  obtain ⟨V, ⟨e⟩⟩ := h U y hy
  exact ⟨yoneda.obj V, isAlgebraicSpace_yoneda B _ _ V,
    ⟨(reindexEquivalence M hy).trans (equivalenceOverOfPointwiseEquiv e)⟩⟩

/-- Scheme-represented markings of objects in a DM stack form a DM stack. -/
theorem total_isDM (hY : Stack.IsDeligneMumfordStack.{u, w} B S hS Y.val)
    (h : RepresentedOnSchemes Y M) :
    Stack.IsDeligneMumfordStack.{u, w} B S hS (total Y M).val :=
  dm_of_representable B S hS (projection Y M) (projection_representable Y M h) hY

end Nyll.ModuliOfCurves.Markings
