/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Spaces.Markings
public import StacksFrontier.AlgebraicGeometry.Stacks.PresheafRepresentability

/-!
# Evaluating a cartesian family on a scheme

A family indexed by the schemes over U is determined by its value at the
identity of U. We express the presheaf of sections as the fiber of the
total presheaf at this test object, retaining the base comparison. In
particular it is an algebraic space over U if the total presheaf at the
identity is algebraic over the original base.
-/

@[expose] public section

noncomputable section

namespace Nyll.ModuliOfCurves.Spaces.Family

open CategoryTheory CategoryTheory.OverShriek AlgebraicGeometry Opposite

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (U : BigFppfOver B S hS)

local notation "D" => BigFppfOver B U.left.obj U.left.property
local notation "I" => Over.mk (𝟙 U.left)
local notation "R₀" => Over.map U.hom

/-- The canonical arrow to the identity of the slice. -/
def toIdentity (T : D) : T ⟶ I := Over.homMk T.hom (Category.comp_id _)

/-- Relate the original object U to postcomposition applied to the identity of U. -/
def identityMap : Over.mk U.hom ⟶ (R₀).obj I :=
  Over.homMk (𝟙 U.left) rfl

theorem identityMap_comp (T : D) :
    overMapTautHom U.hom T ≫ identityMap U = (R₀).map (toIdentity U T) :=
  Over.OverMorphism.ext (Category.comp_id T.hom)

variable (F : Family (B := B) (S := S) (hS := hS) (Over.map U.hom))

/-- The fiber on the smaller site over the canonical map from U. -/
abbrev schemeFiber :=
  fibreOfSection U.hom (F.proj.app I) (yoneda.map (identityMap U))

/-- Classify the sections over T by points of that fiber. -/
def sectionClassification (T : D) : F.Section T ≃ (schemeFiber U F).obj (op T) := by
  refine (F.sectionEquiv (toIdentity U T)).trans ?_
  apply Equiv.subtypeEquiv (Equiv.refl _)
  intro x
  change _ = (R₀).map (toIdentity U T) ↔ _ = overMapTautHom U.hom T ≫ identityMap U
  rw [identityMap_comp]
  rfl

theorem sectionClassification_val (T : D) (s : F.Section T) :
    (sectionClassification U F T s).val =
      (F.total.map (toIdentity U T)).app (op ((R₀).obj T)) s.val := rfl

/-- The equivalence commutes with change of test scheme. -/
def sectionsIso : F.sections ≅ schemeFiber U F := by
  refine NatIso.ofComponents (fun T => (sectionClassification U F T.unop).toIso) ?_
  intro T V g
  apply ConcreteCategory.hom_ext
  intro s
  change F.Section T.unop at s
  apply Subtype.ext
  change (sectionClassification U F V.unop (F.pull g.unop s)).val =
    (F.total.obj I).map ((R₀).map g.unop).op (sectionClassification U F T.unop s).val
  have he : toIdentity U V.unop = g.unop ≫ toIdentity U T.unop :=
    Over.mkIdTerminal.hom_ext _ _
  rw [sectionClassification_val U F V.unop, sectionClassification_val U F T.unop s,
    he, F.total.map_comp,
    NatTrans.comp_app_apply, F.pull_apply, NatTrans.naturality_apply]

/-- Algebraicity of the presheaf of sections follows from a single total space. -/
theorem sections_algebraic (hF : IsAlgebraicSpace B S hS (F.total.obj I)) :
    IsAlgebraicSpace B U.left.obj U.left.property F.sections := by
  refine AlgebraicGeometry.isAlgebraicSpace_of_iso B _ _ (sectionsIso U F) ?_
  apply Space.isAlgebraicSpace_fibreOfSection B S hS U
  exact isAlgebraicSpace_pullback B S hS _ _ (isAlgebraicSpace_yoneda B S hS _)
    hF (isAlgebraicSpace_yoneda B S hS _)

end Nyll.ModuliOfCurves.Spaces.Family
