/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Completion.SharpInvariant
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.FundamentalGroup
public import Nyll.EtaleHomotopy.Pro.NaturalTransformation

/-!
# Weak equivalences induce isomorphisms on fundamental pro-groups

For the fundamental group the derived coskeleton tower is already
stable at stage one. The comparison is the actual map given by the
tower unit. Applying the general invariant criterion gives the degree
one implication of Friedlander, Theorem 6.2 (a) to (b).
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite

universe w t u

namespace EtaleHomotopy

/-- Fundamental pro-groups of pointed pro-homotopy types. -/
def homotopyProπ₁ : Pro.{w, t} HoPointedSSet.{u} ⥤ Pro.{w, t} GrpCat.{u} :=
  Pro.map homotopyπ₁

/-- Taking the levelwise homotopy type does not change the fundamental pro-group. -/
def homotopyProπ₁Iso :
    Pro.map.{w, t} pointedHomotopyType.{u} ⋙ homotopyProπ₁ ≅ ProSSet.π₁ :=
  eqToIso (Pro.map_comp pointedHomotopyType homotopyπ₁).symm ≪≫
    Pro.mapNatIso homotopyπ₁Iso

namespace Coskeleton

/-- The actual derived unit preserves simplicial π₁ at every positive stage. -/
theorem isIso_toDerived_π₁ (X : PointedSSet.{u}) (k : ℕᵒᵖ) (hk : 1 ≤ k.unop) :
    IsIso (simplicialπ₁.map (toDerived X k)) := by
  erw [toDerived_eq, simplicialπ₁.map_comp]
  exact IsIso.comp_isIso' (isIso_toSingularRealizationπ₁_app X)
    (isIso_pointedUnit_π₁ _ (Nat.succ_le_succ hk))

/-- The same stability statement in the localization. -/
theorem isIso_toDerived_homotopyπ₁ (X : PointedSSet.{u}) (k : ℕᵒᵖ) (hk : 1 ≤ k.unop) :
    IsIso (homotopyπ₁.map (pointedHomotopyType.map (toDerived X k))) :=
  (NatIso.isIso_map_iff homotopyπ₁Iso _).mpr (isIso_toDerived_π₁ X k hk)

/-- The fundamental pro-group is unchanged by the full derived coskeleton tower. -/
def sharpπ₁Iso : homotopyProπ₁.{w, t, u} ≅ sharp ⋙ homotopyProπ₁ :=
  invariantIso homotopyπ₁ 1 isIso_toDerived_homotopyπ₁

end Coskeleton

/-- Weak equivalences of pointed pro-homotopy types induce isomorphisms
on fundamental pro-groups. -/
theorem isIso_π₁_of_weakEquivalence {X Y : Pro.{w, t} HoPointedSSet.{u}} (f : X ⟶ Y)
    (hf : proWeakEquivalences f) : IsIso (homotopyProπ₁.map f) :=
  Coskeleton.isIso_map_of_weakEquivalence homotopyπ₁ 1
    Coskeleton.isIso_toDerived_homotopyπ₁ f hf

/-- The concrete form for morphisms between pro-simplicial sets. -/
theorem ProSSet.isIso_π₁_of_weakEquivalence {X Y : Pro.{w, t} PointedSSet.{u}} (f : X ⟶ Y)
    (hf : proWeakEquivalences ((Pro.map pointedHomotopyType).map f)) : IsIso (π₁.map f) :=
  (NatIso.isIso_map_iff homotopyProπ₁Iso f).mp
    (EtaleHomotopy.isIso_π₁_of_weakEquivalence _ hf)

end EtaleHomotopy
