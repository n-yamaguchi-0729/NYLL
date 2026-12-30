/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Spaces.TestScheme
public import Nyll.ModuliOfCurves.Stacks.Marked

/-!
# The forgetful morphism for families of algebraic spaces

The two inputs are a category fibered in groupoids and a cartesian
family of separated algebraic spaces over its objects. We identify
the actual two-fiber over each scheme-valued point with the category
of elements of an algebraic space. No algebraicity assumption on the
marked category is needed.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Spaces.Family

open CategoryTheory AlgebraicGeometry Markings

universe u w

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

private theorem algebraicOnSlice (U : BigFppfOver B S hS)
    {r : BigFppfOver B U.left.obj U.left.property ⥤ BigFppfOver B S hS}
    (he : r = Over.map U.hom) (F : Family r)
    (hF : ∀ d, IsAlgebraicSpace B S hS (F.total.obj d)) :
    IsAlgebraicSpace B U.left.obj U.left.property F.sections := by
  subst r
  exact sections_algebraic U F (hF _)

variable (Y : CatFiberedInGroupoids.{u, u, u + 1, u + 1} (BigFppfOver B S hS))
  {r : Y.val.obj ⥤ BigFppfOver B S hS} (F : Family r)
  (hr : r = Y.val.p)
  (hF : ∀ d, IsAlgebraicSpace B S hS (F.total.obj d))
  (hp : ∀ d, Space.IsSeparated B S hS (F.proj.app d)) (ι : Type) [Finite ι]

include hr hF hp

/-- Over any point of the base category, the pulled-back ordered markings
form an algebraic space over the test scheme. -/
theorem markings_algebraic (U : BigFppfOver B S hS)
    (y : BigFppfOver B U.left.obj U.left.property ⥤ Y.val.obj)
    (hy : y ⋙ Y.val.p = Over.map U.hom) :
    IsAlgebraicSpace B U.left.obj U.left.property (y.op ⋙ F.markings ι) := by
  have he : y ⋙ r = Over.map U.hom := by rw [hr, hy]
  exact algebraicOnSlice U he ((F.configurations ι).reindex y)
    (fun d => F.configurations_algebraic ι hF hp (y.obj d))

/-- Forgetting the labels is representable by algebraic spaces. -/
theorem projection_representable :
    Stack.IsRepresentableByAlgebraicSpaces B S hS (projection Y (F.markings ι)).hom := by
  intro U _ _ y hy
  exact ⟨y.op ⋙ F.markings ι, markings_algebraic Y F hr hF hp ι U y hy,
    ⟨reindexEquivalence (F.markings ι) hy⟩⟩

/-- Ordered markings of a separated family of algebraic spaces over a DM
stack form a DM stack. -/
theorem pointed_isDM (hY : Stack.IsDeligneMumfordStack.{u, w} B S hS Y.val) :
    Stack.IsDeligneMumfordStack.{u, w} B S hS (Markings.total Y (F.markings ι)).val :=
  dm_of_representable B S hS (projection Y (F.markings ι))
    (projection_representable Y F hr hF hp ι) hY

end Nyll.ModuliOfCurves.Spaces.Family
