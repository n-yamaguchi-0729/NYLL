/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Stacks.SchemePoint
public import Nyll.ModuliOfCurves.Stacks.Marked
public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Adding disjoint sections to a Deligne–Mumford stack

The input is a cartesian family of schemes over a category fibered in
groupoids. The family may vary with the object of the stack. For a separated
family in the chosen big site we prove representability of the markings on
each test scheme. For a proper family the size bound is automatic.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Family

open CategoryTheory AlgebraicGeometry Markings
open CategoryTheory.PresheafOfCategories (PointwiseEquiv)

universe u w

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

private theorem representedOnSlice {r : BigFppfOver B S hS ⥤ Scheme.{u}}
    (e : r = BigFppfOver.toScheme B S hS) (F : Family r)
    (hs : ∀ d, IsSeparated (F.proj.app d))
    (hb : ∀ d, B.Contains (F.total.obj d)) (ι : Type) [Finite ι] :
    ∃ V : BigFppfOver B S hS, Nonempty (PointwiseEquiv (F.markings ι) (yoneda.obj V)) := by
  subst r
  let : IsSeparated F.atIdentity.hom := hs (Over.mk (𝟙 (B.obj hS)))
  have hx : B.Contains F.atIdentity.left := hb (Over.mk (𝟙 (B.obj hS)))
  exact ⟨F.configurationObject ι hx, ⟨F.represented ι hx⟩⟩

variable (Y : CatFiberedInGroupoids.{u, u, u + 1, u + 1} (BigFppfOver B S hS))
  (F : Family (Y.val.p ⋙ BigFppfOver.toScheme B S hS))

/-- The configuration scheme represents the markings over any test scheme
mapping to the unmarked category. -/
theorem markings_represented (hs : ∀ d, IsSeparated (F.proj.app d))
    (hb : ∀ d, B.Contains (F.total.obj d)) (ι : Type) [Finite ι] :
    RepresentedOnSchemes Y (F.markings ι) := by
  intro U y hy
  have he : y ⋙ (Y.val.p ⋙ BigFppfOver.toScheme B S hS) =
      BigFppfOver.toScheme B U.left.obj U.left.property := by
    rw [← Functor.assoc, hy]
    rfl
  exact representedOnSlice he (F.reindex y) (fun d => hs (y.obj d))
    (fun d => hb (y.obj d)) ι

/-- Adding any finite number of pairwise disjoint ordered sections of a
proper scheme family to a DM stack yields a DM stack. -/
theorem pointed_isDM (hY : Stack.IsDeligneMumfordStack.{u, w} B S hS Y.val)
    (hp : ∀ d, IsProper (F.proj.app d)) (ι : Type) [Finite ι] :
    Stack.IsDeligneMumfordStack.{u, w} B S hS (Markings.total Y (F.markings ι)).val := by
  apply Markings.total_isDM Y _ hY
  apply markings_represented Y F
  · intro d
    let : IsProper (F.proj.app d) := hp d
    infer_instance
  · intro d
    let : IsProper (F.proj.app d) := hp d
    exact Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact (F.proj.app d)
      (Y.val.p.obj d).left.property

end Nyll.ModuliOfCurves.Family
