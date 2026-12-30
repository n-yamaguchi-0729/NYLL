/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Completion.SharpUnit

/-!
# The singular realization in the pointed homotopy category

The point of the singular realization is induced by the adjunction unit.
This functor inverts pointed weak equivalences after localization. Its
cone into the derived tower uses only the ordinary coskeleton units.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite ContinuousMap

universe u

namespace EtaleHomotopy.Coskeleton

/-- A homotopy equivalence of spaces induces a weak equivalence of singular complexes. -/
theorem singular_weakEquivalence {A B : TopCat.{u}} (f : A ⟶ B)
    (e : A ≃ₕ B) (h : e.toFun = f.hom) :
    simplicialWeakEquivalences (TopCat.toSSet.map f) := by
  let g : B ⟶ A := TopCat.ofHom e.invFun
  have h₁ : Nonempty (TopCat.Homotopy (f ≫ g) (𝟙 A)) := by
    change (e.invFun.comp f.hom).Homotopic (ContinuousMap.id A)
    rw [← h]
    exact e.left_inv
  have h₂ : Nonempty (TopCat.Homotopy (g ≫ f) (𝟙 B)) := by
    change (f.hom.comp e.invFun).Homotopic (ContinuousMap.id B)
    rw [← h]
    exact e.right_inv
  let F := TopCat.toSSet ⋙ SSet.toTop
  refine ⟨⟨(F.map f).hom, (F.map g).hom, ?_, ?_⟩, rfl⟩
  · have k : TopCat.Homotopy (F.map (f ≫ g)) (F.map (𝟙 A)) :=
      realizeSimplicialHomotopy h₁.some.toSSet
    rw [F.map_comp, F.map_id] at k
    exact ⟨k⟩
  · have k : TopCat.Homotopy (F.map (g ≫ f)) (F.map (𝟙 B)) :=
      realizeSimplicialHomotopy h₂.some.toSSet
    rw [F.map_comp, F.map_id] at k
    exact ⟨k⟩

/-- Singular realization preserves pointed weak equivalences. -/
theorem singularRealization_inverts :
    pointedWeakEquivalences.{u}.IsInvertedBy (singularRealization ⋙ pointedHomotopyType) := by
  intro X Y f hf
  obtain ⟨e, h⟩ := hf
  exact isIso_pointedHomotopyType_map (f := singularRealization.map f)
    (singular_weakEquivalence (SSet.toTop.map f.right) e h)

/-- Singular realization on the pointed homotopy category. -/
def singularType : HoPointedSSet.{u} ⥤ HoPointedSSet.{u} :=
  Localization.lift _ singularRealization_inverts pointedHomotopyType

/-- The singular realization before and after localization. -/
def singularTypeIso :
    pointedHomotopyType.{u} ⋙ singularType ≅ singularRealization ⋙ pointedHomotopyType :=
  Localization.fac _ singularRealization_inverts _

/-- On concrete pointed objects the comparison uses the ordinary coskeleton units. -/
def singularTypesCone : (singularRealization.{u} ⋙ pointedHomotopyType) ⋙
    Functor.const ℕᵒᵖ ⟶ derivedTypes where
  app X :=
    { app k := pointedHomotopyType.map
        ((pointedUnit (k.unop + 1)).app (singularRealization.obj X))
      naturality := by
        intro i j a
        have h := pointedUnit_lower (singularRealization.obj X) (Nat.succ_le_succ a.unop.le)
        exact (Category.id_comp _).trans ((congrArg pointedHomotopyType.map h.symm).trans
          (pointedHomotopyType.map_comp _ _)) }
  naturality _ _ f := NatTrans.ext (funext fun k ↦
    (pointedHomotopyType.map_comp (singularRealization.map f) _).symm.trans
      ((congrArg pointedHomotopyType.map
        ((pointedUnit (k.unop + 1)).naturality (singularRealization.map f))).trans
        (pointedHomotopyType.map_comp _ _)))

local instance : Localization.Lifting pointedHomotopyType.{u} pointedWeakEquivalences
    ((singularRealization ⋙ pointedHomotopyType) ⋙ Functor.const ℕᵒᵖ)
    (singularType ⋙ Functor.const ℕᵒᵖ) :=
  ⟨Functor.isoWhiskerRight singularTypeIso (Functor.const ℕᵒᵖ)⟩

local instance : Localization.Lifting pointedHomotopyType.{u} pointedWeakEquivalences
    derivedTypes onHomotopy := ⟨onHomotopyIso⟩

/-- The comparison cone on the pointed homotopy category. -/
def singularCone : singularType.{u} ⋙ Functor.const ℕᵒᵖ ⟶ onHomotopy :=
  Localization.liftNatTrans pointedHomotopyType pointedWeakEquivalences
    ((singularRealization ⋙ pointedHomotopyType) ⋙ Functor.const ℕᵒᵖ)
    derivedTypes (singularType ⋙ Functor.const ℕᵒᵖ) onHomotopy singularTypesCone

theorem singularCone_app (X : PointedSSet.{u}) (k : ℕᵒᵖ) :
    (singularCone.app (pointedHomotopyType.obj X)).app k =
      singularTypeIso.hom.app X ≫ pointedHomotopyType.map
        ((pointedUnit (k.unop + 1)).app (singularRealization.obj X)) ≫
          (onHomotopyIso.inv.app X).app k := by
  unfold singularCone
  rw [Localization.liftNatTrans_app, NatTrans.comp_app, NatTrans.comp_app]
  rfl

end EtaleHomotopy.Coskeleton
