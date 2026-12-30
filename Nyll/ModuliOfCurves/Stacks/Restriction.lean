/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.CategoryTheory.Sites.Stack.IsomPresheaf

/-!
# Testing injectivity on the stabilizer

Use the chosen cartesian lift to read a section of the isomorphism
presheaf as an actual arrow of the category of families. Two sections
which agree after restriction give a vertical endomorphism restricting
to the identity. This is the kernel test in a form that also applies
to the category of disjoint markings.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Infinitesimal

open CategoryTheory CategoryTheory.Functor Opposite

attribute [local implicit_reducible] Fiber Fiber.fiberInclusion

universe v w u t

variable {C : Type u} [Category.{v} C] {D : Type t} [Category.{w} D]
  (p : D ⥤ C) [p.IsFibered] {U : C}

/-- To test equality of two automorphisms after restriction along `h`, it suffices
to test vertical endomorphisms acting trivially on the restricted family. -/
theorem injective_isom_of_vertical (x : p.Fiber U) {g₁ g₂ : Over U} (h : g₁ ⟶ g₂)
    (htriv : ∀ {E Y : D} (q : E ⟶ x.val) [p.IsHomLift g₂.hom q]
      (j : Y ⟶ E) [p.IsHomLift h.left j] (f : E ⟶ E) [p.IsHomLift (𝟙 g₂.left) f],
        j ≫ f = j → f = 𝟙 E) :
    Function.Injective ((p.isomPresheaf x x).map h.op) := by
  intro a b he
  let m : pullbackFiber p x g₂.hom ⟶ pullbackFiber p x g₂.hom := a.val
  let n : pullbackFiber p x g₂.hom ⟶ pullbackFiber p x g₂.hom := b.val
  have : IsIso n := b.property
  have hres : morRestrict p x x h m = morRestrict p x x h n := congrArg Subtype.val he
  have hcomp : pullbackFiberMap p x h ≫ Fiber.fiberInclusion.map m =
      pullbackFiberMap p x h ≫ Fiber.fiberInclusion.map n := by
    rw [← fiberInclusion_map_morRestrict_comp_pullbackFiberMap,
      ← fiberInclusion_map_morRestrict_comp_pullbackFiberMap, hres]
  have hm : Fiber.fiberInclusion.map (m ≫ inv n) = 𝟙 _ := by
    refine htriv (IsPreFibered.pullbackMap x.property g₂.hom) (pullbackFiberMap p x h) _ ?_
    rw [Functor.map_comp, ← Category.assoc, hcomp, Category.assoc, ← Functor.map_comp,
      IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  have hk : m ≫ inv n = 𝟙 _ :=
    Fiber.hom_ext (hm.trans (Fiber.fiberInclusion.map_id _).symm)
  apply Subtype.ext
  change m = n
  calc
    m = (m ≫ inv n) ≫ n := by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    _ = n := by rw [hk, Category.id_comp]

end Nyll.ModuliOfCurves.Infinitesimal
