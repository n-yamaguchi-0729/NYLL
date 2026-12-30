/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Spaces.Labels
public import Nyll.ModuliOfCurves.Stacks.Curves
public import StacksFrontier.CategoryTheory.FiberedCategory.ElementsMap
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentabilityPostcomp

/-!
# Forgetting a subset of the labels on a curve

The morphism keeps the underlying family and all the specified labels.
The triangle over the unmarked category commutes strictly. The two other
sides are representable by algebraic spaces, so this morphism is too.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry
open CategoryTheory.PresheafOfCategories (elementsMap)

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace Markings

variable (Y : CatFiberedInGroupoids.{u, u, u + 1, u + 1} (BigFppfOver B S hS))
  {M N : Y.val.objᵒᵖ ⥤ Type u} (α : M ⟶ N)

/-- Apply a natural transformation to a marking, leaving the family unchanged. -/
def map : total Y M ⟶ total Y N :=
  InducedBicategory.mkHom (show (total Y M).val ⥤ᵇ (total Y N).val from
    ⟨elementsMap α, rfl⟩)

theorem map_projection : map Y α ≫ projection Y N = projection Y M := rfl

/-- Any transformation between two representable choices of markings is representable. -/
theorem map_representable
    (hM : Stack.IsRepresentableByAlgebraicSpaces B S hS (projection Y M).hom)
    (hN : Stack.IsRepresentableByAlgebraicSpaces B S hS (projection Y N).hom) :
    Stack.IsRepresentableByAlgebraicSpaces B S hS (map Y α).hom :=
  Stack.isRepresentableByAlgebraicSpaces_of_postcomp B S hS
    (𝒳 := total Y N) (𝒴 := total Y M) (𝒵 := Y)
    (projection Y N).hom (projection Y M).hom (map Y α).hom (Iso.refl _) hN hM

end Markings

namespace Curves

variable {hZ : B.Contains integerBase}
  {Y : CatFiberedInGroupoids.{u, u, u + 1, u + 1} (BigFppfOver B integerBase hZ)}
  (a : Y ⟶ curvesSmall B hZ) {ι κ τ : Type} (i : ι ↪ κ)

/-- Keep the labels listed by the embedding and forget the others. -/
abbrev forgetAlong : pointed a κ ⟶ pointed a ι :=
  Markings.map Y ((family a).select i)

theorem forgetAlong_comp (j : κ ↪ τ) :
    forgetAlong a j ≫ forgetAlong a i = forgetAlong a (i.trans j) := rfl

theorem forgetAlong_representable [Finite ι] [Finite κ] :
    Stack.IsRepresentableByAlgebraicSpaces B integerBase hZ (forgetAlong a i).hom :=
  Markings.map_representable Y ((family a).select i)
    (forget_representable a κ) (forget_representable a ι)

end Curves

end Nyll.ModuliOfCurves
