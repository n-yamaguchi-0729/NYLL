/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Stacks.Lifts
public import Nyll.ModuliOfCurves.Stacks.PointedSpaces

/-!
# Algebraicity of the space of lifts

The presheaf of lifts is the pullback of the transformation against
the prescribed marking, regarded as a section on the slice site.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Markings.Lifts

open CategoryTheory AlgebraicGeometry

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {D : Type (u + 1)} [Category.{u} D] {M N : Dᵒᵖ ⥤ Type u}
  (α : M ⟶ N) (y : BigFppfOver B S hS ⥤ El N)

local notation "I" => Over.mk (𝟙 (ObjectProperty.FullSubcategory.mk S hS : B.Schemes))

/-- Forget the equality to the prescribed section. -/
def inclusion : lifts α y ⟶ (y ⋙ forget N).op ⋙ M where
  app _ := ↾Subtype.val
  naturality _ _ _ := rfl

/-- The map to the final presheaf, represented by the identity of S. -/
def structureMap : lifts α y ⟶ yoneda.obj I where
  app _ := ↾fun _ => Over.mkIdTerminal.from _
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => Over.mkIdTerminal.hom_ext _ _

/-- The prescribed marking of the family on the slice as a section over S. -/
def prescribed : yoneda.obj I ⟶ (y ⋙ forget N).op ⋙ N where
  app T := ↾fun _ => (y.obj T.unop).fiber.as
  naturality := by
    intro T V g
    apply ConcreteCategory.hom_ext
    intro x
    exact Discrete.eq_of_hom (y.map g.unop).fiber

theorem isPullback :
    IsPullback (inclusion α y) (structureMap α y)
      (Functor.whiskerLeft (y ⋙ forget N).op α) (prescribed y) := by
  refine isPullback_of_existsUnique_app ?_ ?_
  · apply NatTrans.ext
    funext T
    exact ConcreteCategory.hom_ext _ _ fun m => m.property
  · intro T m t h
    exact ⟨⟨m, h⟩, ⟨rfl, Over.mkIdTerminal.hom_ext _ _⟩,
      fun _ h' => Subtype.ext h'.1⟩

/-- The actual lift presheaf is an algebraic space if both choices of markings are. -/
theorem algebraic
    (hM : IsAlgebraicSpace B S hS ((y ⋙ forget N).op ⋙ M))
    (hN : IsAlgebraicSpace B S hS ((y ⋙ forget N).op ⋙ N)) :
    IsAlgebraicSpace B S hS (lifts α y) :=
  isAlgebraicSpace_of_isPullback hM (isAlgebraicSpace_yoneda B S hS I)
    hN.isSheaf hN.diagonal_representable (isPullback α y)

end Nyll.ModuliOfCurves.Markings.Lifts
