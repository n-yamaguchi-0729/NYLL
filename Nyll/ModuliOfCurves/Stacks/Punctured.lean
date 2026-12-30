/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Spaces.Extra
public import Nyll.ModuliOfCurves.Stacks.Forget
public import Nyll.ModuliOfCurves.Stacks.LiftSpace
public import StacksFrontier.CategoryTheory.FiberedCategory.ElementsSection

/-!
# The two-fiber of forgetting the last section

For a test with n disjoint sections, the two-fiber of the last forgetful
map is the algebraic space of sections avoiding those n graphs. The
description is natural on the entire slice, with no field or reducedness
assumption on the test.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Spaces.Family

open CategoryTheory AlgebraicGeometry Markings
open CategoryTheory.PresheafOfCategories (elementsMap equivalenceOverOfIso)

universe u v w

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {n : ℕ}

section Presheaf

variable {D : Type (u + 1)} [Category.{u} D] {r : D ⥤ BigFppfOver B S hS}
  (F : Family r) {T : Type w} [Category.{v} T] (y : T ⥤ El (F.markings (Fin n)))

/-- Sections of the family with the graphs of the prescribed markings removed. -/
def punctured : Subfunctor ((y ⋙ forget (F.markings (Fin n))).op ⋙ F.sections) where
  obj U := {z | F.Avoids (y.obj U.unop).fiber.as z}
  map := by
    intro U V g z hz
    let α : F.markings (Fin (n + 1)) ⟶ F.markings (Fin n) := F.select Fin.castSuccEmb
    let a : (lifts α y).obj U := F.extend (y.obj U.unop).fiber.as z hz
    let b : F.Extensions (y.obj V.unop).fiber.as := (lifts α y).map g a
    have h : F.coordinate b.val (Fin.last n) = F.pull (y.map g.unop).base z := by
      refine (F.coordinate_pull (y.map g.unop).base a.val (Fin.last n)).trans ?_
      exact congrArg (F.pull (y.map g.unop).base) (congrArg Subtype.val
        ((F.extraEquiv (y.obj U.unop).fiber.as).apply_symm_apply ⟨z, hz⟩))
    exact (congrArg (F.Avoids (y.obj V.unop).fiber.as) h).mp (F.last_avoids _ b)

/-- Lifting the n markings is equivalent to choosing a section of the punctured family. -/
def puncturedIso :
    lifts (F.select (Fin.castSuccEmb (n := n))) y ≅ (F.punctured y).toFunctor :=
  NatIso.ofComponents (fun U => (F.extraEquiv (y.obj U.unop).fiber.as).toIso) (by
    intro U V g
    apply ConcreteCategory.hom_ext
    intro a
    exact Subtype.ext (F.coordinate_pull (y.map g.unop).base a.val (Fin.last n)))

end Presheaf

variable (Y : CatFiberedInGroupoids.{u, u, u + 1, u + 1} (BigFppfOver B S hS))
  {r : Y.val.obj ⥤ BigFppfOver B S hS} (F : Family r)
  (U : BigFppfOver B S hS)
  (y : BigFppfOver B U.left.obj U.left.property ⥤ El (F.markings (Fin n)))
  (hy : y ⋙ (forget (F.markings (Fin n)) ⋙ Y.val.p) = Over.map U.hom)

include hy in
/-- Algebraicity of the particular presheaf of avoiding sections. -/
theorem punctured_algebraic (hr : r = Y.val.p)
    (hF : ∀ d, IsAlgebraicSpace B S hS (F.total.obj d))
    (hp : ∀ d, Space.IsSeparated B S hS (F.proj.app d)) :
    IsAlgebraicSpace B U.left.obj U.left.property (F.punctured y).toFunctor := by
  let a := y ⋙ forget (F.markings (Fin n))
  have ha : a ⋙ Y.val.p = Over.map U.hom := hy
  exact AlgebraicGeometry.isAlgebraicSpace_of_iso B _ _ (F.puncturedIso y).symm
    (Lifts.algebraic (F.select Fin.castSuccEmb) y
      (markings_algebraic Y F hr hF hp (Fin (n + 1)) U a ha)
      (markings_algebraic Y F hr hF hp (Fin n) U a ha))

/-- The comparison retains the isomorphism of the old pointed objects in the two-fiber. -/
def forgetLastFiberEquivalence :
    StacksRepresentableCFG.EquivalenceOver
      (TwoFibreProductOver.fst (Over.map U.hom)
        (forget (F.markings (Fin (n + 1))) ⋙ Y.val.p)
        (forget (F.markings (Fin n)) ⋙ Y.val.p) y
        (elementsMap (F.select Fin.castSuccEmb))) (forget (F.punctured y).toFunctor) :=
  (Lifts.equivalence (F.select Fin.castSuccEmb) hy).trans (equivalenceOverOfIso (F.puncturedIso y))

end Nyll.ModuliOfCurves.Spaces.Family
