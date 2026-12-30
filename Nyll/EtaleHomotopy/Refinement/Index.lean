/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Refinement

/-!
# Rigid hypercovers over ordinary schemes

On a constant base all horizontal maps of a rigid hypercover are
isomorphisms. Thus one row contains the whole diagram up to canonical
isomorphism. This is the first reduction in Friedlander, Proposition 4.5.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- The rigid index category for an ordinary scheme. -/
structure RigidIndex (P : PointFamily.{u}) (X : Scheme.{u}) where
  /-- The rigid hypercover. -/
  val : RigidHypercover P X
  /-- Vertical degeneracies respect the chosen geometric points. -/
  pointed : val.Pointed

namespace RigidIndex

variable {P : PointFamily.{u}} {X : Scheme.{u}}

/-- A map of rigid hypercovers over the identity. We take the arrow universe
to agree with that of the indexing category for simplicial schemes. -/
structure Arrow (U V : RigidIndex P X) : Type (u + 1) where
  /-- Underlying map over the identity. -/
  overId : U.val.Hom V.val (𝟙 X)

instance (U V : RigidIndex P X) : Subsingleton (Arrow U V) where
  allEq
    | ⟨f⟩, ⟨g⟩ => congrArg Arrow.mk (Subsingleton.elim f g)

instance : SmallCategory (RigidIndex P X) where
  Hom := Arrow
  id U := ⟨U.val.id⟩
  comp φ ψ := ⟨(φ.overId.comp ψ.overId).changeBase (Category.id_comp _)⟩
  id_comp _ := Subsingleton.elim _ _
  comp_id _ := Subsingleton.elim _ _
  assoc _ _ _ := Subsingleton.elim _ _

instance : Quiver.IsThin (RigidIndex P X) := fun U V =>
  inferInstanceAs (Subsingleton (Arrow U V))

/-- A refinement viewed as a map of rigid diagrams. -/
abbrev overId {U V : RigidIndex P X} (φ : U ⟶ V) : U.val.Hom V.val (𝟙 X) := Arrow.overId φ

/-- The constant simplicial scheme on a scheme. -/
abbrev constantBase (X : Scheme.{u}) : SimplicialObject Scheme.{u} :=
  (Functor.const _).obj X

instance [IsLocallyNoetherian X] : LocallyNoetherianLevels (constantBase X) where
  level _ := inferInstanceAs (IsLocallyNoetherian X)

/-- Repeat a rigid hypercover in all base degrees. -/
def constant (P : PointFamily.{u}) (X : Scheme.{u}) :
    RigidIndex P X ⥤ HRR P (constantBase X) where
  obj U :=
    { row := fun _ => U.val
      map := fun _ => U.val.id
      pointed := fun _ => U.pointed }
  map φ := ⟨fun _ => overId φ⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

end RigidIndex

/-- Evaluation of a rigid hypercover at one base degree. -/
def HRR.evaluate (P : PointFamily.{u}) (X : SimplicialObject Scheme.{u})
    (s : SimplexCategoryᵒᵖ) : HRR P X ⥤ RigidIndex P (X.obj s) where
  obj U := ⟨U.row s, U.pointed s⟩
  map φ := ⟨(overId φ).app s⟩
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

namespace RigidIndex

variable (P : PointFamily.{u}) (X : Scheme.{u})

/-- Rigid hypercovers of a constant simplicial scheme are equivalent to ordinary
rigid hypercovers. Any base degree can be used for the inverse. -/
def constantEquivalence (s : SimplexCategoryᵒᵖ) :
    RigidIndex P X ≌ HRR P (constantBase X) where
  functor := constant P X
  inverse := HRR.evaluate P (constantBase X) s
  unitIso := Iso.refl _
  counitIso := NatIso.ofComponents (fun U =>
    { hom := ⟨fun t => U.map (SimplexCategory.const t.unop s.unop 0).op⟩
      inv := ⟨fun t => U.map (SimplexCategory.const s.unop t.unop 0).op⟩
      hom_inv_id := Subsingleton.elim _ _
      inv_hom_id := Subsingleton.elim _ _ }) (fun _ => Subsingleton.elim _ _)
  functor_unitIso_comp _ := Subsingleton.elim _ _

instance [IsLocallyNoetherian X] : IsCofiltered (RigidIndex P X) :=
  IsCofiltered.of_equivalence (constantEquivalence P X (op ⦋0⦌)).symm

end RigidIndex

end EtaleHomotopy
