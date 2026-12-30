/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Stacks.Restriction
public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Restriction through the iterated slice

Transport the kernel test to the site's slice where the isomorphism
space is defined. The comparison uses the unit isomorphism, so the
chosen total bases need not agree by definitional equality.
-/

@[expose] public section

namespace Nyll.ModuliOfCurves.Infinitesimal

open CategoryTheory CategoryTheory.Functor Opposite

universe u v w t

private theorem injective_map_of_unit {C : Type u} [Category.{v} C]
    (P : Cᵒᵖ ⥤ Type w) {F : C ⥤ C} (e : 𝟭 C ≅ F) {A D : C} (j : A ⟶ D)
    (h : Function.Injective (P.map j.op)) :
    Function.Injective (P.map (F.map j).op) := by
  have he : P.map (e.hom.app D).op ≫ P.map j.op =
      P.map (F.map j).op ≫ P.map (e.hom.app A).op := by
    rw [← P.map_comp, ← P.map_comp, ← op_comp, ← op_comp]
    exact congrArg (fun a => P.map a.op) (e.hom.naturality j)
  intro x y hxy
  apply (ConcreteCategory.bijective_of_isIso (P.map (e.hom.app D).op)).1
  apply h
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, he,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hxy]

variable {C : Type u} [Category.{v} C] {S : C} {D : Type t} [Category.{w} D]
  (p : D ⥤ Over S) [p.IsFibered] {U : Over S}

theorem injective_on_slice_of_vertical (x : p.Fiber U) {g₁ g₂ : Over U} (h : g₁ ⟶ g₂)
    (htriv : ∀ {E Y : D} (q : E ⟶ x.val) [p.IsHomLift g₂.hom q]
      (j : Y ⟶ E) [p.IsHomLift h.left j] (f : E ⟶ E) [p.IsHomLift (𝟙 g₂.left) f],
        j ≫ f = j → f = 𝟙 E) :
    Function.Injective (((Over.iteratedSliceBackward U).op ⋙ p.isomPresheaf x x).map
      ((Over.iteratedSliceForward U).map h).op) :=
  injective_map_of_unit (p.isomPresheaf x x) (Over.iteratedSliceEquiv U).unitIso h
    (injective_isom_of_vertical p x h htriv)

end Nyll.ModuliOfCurves.Infinitesimal
