/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Covers.Inertia
public import Nyll.ModuliOfCurves.Stacks.Reindex
public import StacksFrontier.CategoryTheory.FiberedCategory.ElementsMap

/-!
# Stabilizers of markings

A vertical automorphism of a marked object gives an automorphism of the
unmarked object, and its image consists exactly of the automorphisms
fixing the prescribed marking. Faithfulness here refers to forgetting
labels on objects, independently of the kernel of the inertia map into
the fiber group.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Cover

open CategoryTheory AlgebraicGeometry Markings
open CategoryTheory.PresheafOfCategories (elementsIsoOfBaseIso elementsMap)

universe u v w s v' w'

variable {D : Type w} [Category.{v} D] (r : D ⥤ Scheme.{u})

/-- Faithful functors inject the vertical automorphisms. -/
theorem mapVertical_injective {E : Type w'} [Category.{v'} E] (y : E ⥤ D)
    [y.Faithful] (e : E) : Function.Injective (mapVertical r y e) := by
  intro a b h
  apply Subtype.ext
  apply Aut.ext
  apply Iso.ext
  apply y.map_injective
  exact congrArg (fun x : vertical r (y.obj e) => x.val.asIso.hom) h

variable {M N : Dᵒᵖ ⥤ Type s} (A : El M)

/-- In the unmarked vertical group the image is the stabilizer of the marking. -/
theorem mem_mapVertical_range (a : vertical r A.base) :
    a ∈ (mapVertical r (forget M) A).range ↔
      M.map a.val.asIso.hom.op A.fiber.as = A.fiber.as := by
  constructor
  · rintro ⟨b, rfl⟩
    exact (Discrete.eq_of_hom b.val.asIso.hom.fiber).symm
  · intro ha
    let b : A ≅ A := elementsIsoOfBaseIso a.val.asIso ha.symm
    have hb : Aut.of b ∈ vertical (forget M ⋙ r) A := by
      change (forget M ⋙ r).mapAut A (Aut.of b) = 1
      apply Aut.ext
      apply Iso.ext
      exact vertical_map r A.base a
    refine ⟨⟨Aut.of b, hb⟩, ?_⟩
    apply Subtype.ext
    apply Aut.ext
    apply Iso.ext
    rfl

/-- In particular the map on stabilizers is injective when retaining any subtuple. -/
theorem retain_injective (α : M ⟶ N) :
    Function.Injective (mapVertical (forget N ⋙ r) (elementsMap α) A) := by
  let : (elementsMap α).Faithful :=
    CategoryTheory.PresheafOfCategories.faithful_elementsMap α
  exact mapVertical_injective _ _ _

end Nyll.ModuliOfCurves.Cover
