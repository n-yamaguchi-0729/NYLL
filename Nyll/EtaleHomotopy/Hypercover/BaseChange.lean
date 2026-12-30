/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Refinement

/-!
# Rigid base change

Unlike a levelwise fibre product, rigid base change selects connected
components after imposing the matching conditions in each degree. The
universal property yields a functor of index categories and the comparison
isomorphisms for identities and composites.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace HRR

variable {P : PointFamily.{u}} {X Y Z : SimplicialObject Scheme.{u}}
  [LocallyNoetherianLevels X] {U : HRR P X} {V : HRR P Y} {f : X ⟶ Y}

/-- The universal property of a rigid pullback, including arbitrary changes of the base. -/
structure IsBaseChange (U : HRR P X) (V : HRR P Y) (f : X ⟶ Y) : Prop where
  /-- The comparison to the given hypercover. -/
  hom : Nonempty (U.OverHom V f)
  /-- Every compatible map factors through this comparison. -/
  lift : ∀ {Z : SimplicialObject Scheme.{u}} [LocallyNoetherianLevels Z] (W : HRR P Z)
    (g : Z ⟶ X), W.OverHom V (g ≫ f) → Nonempty (W.OverHom U g)

/-- The universal family for one target gives the rigid pullback. -/
theorem exists_baseChange (f : X ⟶ Y) (V : HRR P Y) : ∃ U : HRR P X, U.IsBaseChange V f := by
  obtain ⟨U, h⟩ := exists_family_over (Y := fun _ : Unit => Y) (fun _ => V) (fun _ => f)
  exact ⟨U, ⟨h.proj ()⟩, fun W g φ => ⟨h.lift W g (fun _ => φ)⟩⟩

/-- A chosen rigid pullback. -/
def pull (f : X ⟶ Y) (V : HRR P Y) : HRR P X := (exists_baseChange f V).choose

theorem isBaseChange_pull (f : X ⟶ Y) (V : HRR P Y) : (pull f V).IsBaseChange V f :=
  (exists_baseChange f V).choose_spec

/-- The projection of a rigid pullback. -/
def pullMap (f : X ⟶ Y) (V : HRR P Y) : (pull f V).OverHom V f :=
  Classical.choice (isBaseChange_pull f V).hom

/-- Lift a rigid map to the rigid pullback. -/
def pullLift [LocallyNoetherianLevels Z] (f : X ⟶ Y) (V : HRR P Y)
    {W : HRR P Z} (g : Z ⟶ X) (φ : W.OverHom V (g ≫ f)) : W.OverHom (pull f V) g :=
  Classical.choice ((isBaseChange_pull f V).lift W g φ)

/-- A rigid map over `f` determines a refinement of the pullback. -/
def toPull (φ : U.OverHom V f) : U ⟶ pull f V :=
  pullLift f V (𝟙 X) (φ.changeBase (Category.id_comp _).symm)

/-- Refinements of the pullback are in bijection with rigid maps over the given morphism. -/
def pullEquiv (f : X ⟶ Y) (U : HRR P X) (V : HRR P Y) :
    (U ⟶ pull f V) ≃ U.OverHom V f where
  toFun i := precomp i (pullMap f V)
  invFun := toPull
  left_inv _ := Subsingleton.elim _ _
  right_inv _ := Subsingleton.elim _ _

/-- The index functor for the strict étale topological type. -/
def baseChange (P : PointFamily.{u}) (f : X ⟶ Y) : HRR P Y ⥤ HRR P X where
  obj := pull f
  map {V _} i := toPull (postcomp (pullMap f V) i)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Rigid pullback along an identity is canonically isomorphic to the identity. -/
def baseChangeId (P : PointFamily.{u}) (X : SimplicialObject Scheme.{u})
    [LocallyNoetherianLevels X] : baseChange P (𝟙 X) ≅ 𝟭 (HRR P X) :=
  NatIso.ofComponents (fun U =>
    { hom := pullMap (𝟙 X) U
      inv := toPull (f := 𝟙 X) (U := U) (V := U) U.toSimplicialRigidHypercover.id
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ }) (fun _ => Subsingleton.elim _ _)

/-- Iterated rigid pullback agrees with pullback along the composite up to canonical
isomorphism. -/
def baseChangeComp (P : PointFamily.{u}) [LocallyNoetherianLevels Y] (f : X ⟶ Y) (g : Y ⟶ Z) :
    baseChange P (f ≫ g) ≅ baseChange P g ⋙ baseChange P f :=
  NatIso.ofComponents (fun W =>
    { hom := toPull (pullLift g W f (pullMap (f ≫ g) W))
      inv := toPull ((pullMap f (pull g W)).comp (pullMap g W))
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ }) (fun _ => Subsingleton.elim _ _)

end HRR

end EtaleHomotopy
