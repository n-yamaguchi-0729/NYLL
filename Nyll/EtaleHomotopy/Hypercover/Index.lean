/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Simplicial
public import Mathlib.CategoryTheory.Filtered.Basic

/-!
# The index category of pointed rigid hypercovers

Over a fixed simplicial scheme this category is thin. The pointedness condition
concerns vertical degeneracies. It is used in constructing new coverings and
plays no role in the uniqueness proof.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- The base simplicial scheme is locally noetherian in every degree. -/
class LocallyNoetherianLevels (X : SimplicialObject Scheme.{u}) : Prop where
  /-- Local noetherianity at each level. -/
  level (s : SimplexCategoryᵒᵖ) : IsLocallyNoetherian (X.obj s)

/-- A rigid hypercover with the chosen points compatible with vertical degeneracies. -/
structure HRR (P : PointFamily.{u}) (X : SimplicialObject Scheme.{u})
    extends SimplicialRigidHypercover P X where
  /-- Vertical degeneracies preserve marked points. -/
  pointed : toSimplicialRigidHypercover.Pointed

namespace HRR

variable {P : PointFamily.{u}} {X Y Z : SimplicialObject Scheme.{u}}
  {U U' : HRR P X} {V V' : HRR P Y} {W : HRR P Z} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- The maps of rigid hypercovers over a specified morphism of simplicial schemes. -/
abbrev OverHom (U : HRR P X) (V : HRR P Y) (f : X ⟶ Y) :=
  U.toSimplicialRigidHypercover.Hom V.toSimplicialRigidHypercover f

instance : SmallCategory (HRR P X) where
  Hom U V := U.OverHom V (𝟙 X)
  id U := U.toSimplicialRigidHypercover.id
  comp φ ψ := (φ.comp ψ).changeBase (Category.id_comp _)
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

instance : Quiver.IsThin (HRR P X) := fun _ _ =>
  inferInstanceAs (Subsingleton (SimplicialRigidHypercover.Hom _ _ _))

/-- Regard a refinement as a morphism over the identity. -/
abbrev overId (φ : U ⟶ U') : U.OverHom U' (𝟙 X) := φ

/-- Precompose a map over `f` by a refinement. -/
def precomp (i : U' ⟶ U) (φ : U.OverHom V f) : U'.OverHom V f :=
  ((overId i).comp φ).changeBase (Category.id_comp _)

/-- Postcompose a map over `f` by a refinement. -/
def postcomp (φ : U.OverHom V f) (i : V ⟶ V') : U.OverHom V' f :=
  (φ.comp (overId i)).changeBase (Category.comp_id _)

/-- All simplicial and hypercover components of a composite over the identity. -/
theorem overId_comp {U'' : HRR P X} (i : U ⟶ U') (j : U' ⟶ U'')
    (s : SimplexCategoryᵒᵖ) (n : ℕ) :
    ((overId (i ≫ j)).app s).app n trivial =
      ((overId i).app s).app n trivial ≫ ((overId j).app s).app n trivial := rfl

/-- Refinements are determined by their existence. -/
theorem hom_ext (i j : U ⟶ U') : i = j := Subsingleton.elim _ _

end HRR

end EtaleHomotopy
