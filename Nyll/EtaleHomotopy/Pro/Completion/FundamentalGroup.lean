/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Completion.Derived
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Pro
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy

/-!
# Fundamental groups after singular realization

A homotopy equivalence of spaces induces an equivalence of fundamental
groupoids of their singular complexes. This suffices for the fundamental
group of the singular realization to descend to pointed homotopy types.
We retain the comparison from the original simplicial fundamental group
as an explicit natural transformation.
-/

@[expose] public section

noncomputable section

open CategoryTheory ContinuousMap
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- A fully faithful functor induces a bijection of the based automorphism groups. -/
theorem mapAutAt_bijective {C D : Type*} [Category* C] [Category* D]
    {x : C} {y : D} (F : C ⥤ D) [F.Full] [F.Faithful] (h : F.obj x = y) :
    Function.Bijective (mapAutAt F h) := by
  subst y
  exact ((Functor.FullyFaithful.ofFullyFaithful F).autMulEquivOfFullyFaithful x).bijective

/-- Full faithfulness on the fundamental groupoids gives an isomorphism on based groups. -/
theorem simplicialπ₁_isIso_of_fullyFaithful {X Y : PointedSSet.{u}} (f : X ⟶ Y)
    [(SSet.mapFundamentalGroupoid f.right).Full] [(SSet.mapFundamentalGroupoid f.right).Faithful] :
    IsIso (simplicialπ₁.map f) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact mapAutAt_bijective (SSet.mapFundamentalGroupoid f.right)
    (x := SSet.FundamentalGroupoid.mk (baseVertex X))
    (congrArg SSet.FundamentalGroupoid.mk (map_baseVertex f))

/-- An unpointed homotopy inverse suffices for equivalence of fundamental groupoids. -/
theorem isEquivalence_mapFundamentalGroupoid_of_homotopy {X Y : SSet.{u}}
    {f : X ⟶ Y} {g : Y ⟶ X} (h : SSet.Homotopy (f ≫ g) (𝟙 X))
    (k : SSet.Homotopy (g ≫ f) (𝟙 Y)) : (SSet.mapFundamentalGroupoid f).IsEquivalence := by
  have comp {U V W : SSet.{u}} (a : U ⟶ V) (b : V ⟶ W) :
      SSet.mapFundamentalGroupoid (a ≫ b) =
        SSet.mapFundamentalGroupoid a ⋙ SSet.mapFundamentalGroupoid b :=
    SSet.Truncated.mapFundamentalGroupoid_comp ((SSet.truncation 2).map a)
      ((SSet.truncation 2).map b)
  have id (U : SSet.{u}) : SSet.mapFundamentalGroupoid (𝟙 U) = 𝟭 _ :=
    SSet.Truncated.mapFundamentalGroupoid_id ((SSet.truncation 2).obj U)
  exact Functor.IsEquivalence.mk' (SSet.mapFundamentalGroupoid g)
    ((eqToIso (id X).symm ≪≫ (SSet.congrMapFundamentalGroupoid h).symm) ≪≫ eqToIso (comp f g))
    ((eqToIso (comp g f).symm ≪≫ SSet.congrMapFundamentalGroupoid k) ≪≫ eqToIso (id Y))

/-- Homotopy equivalences of spaces induce equivalences of singular fundamental groupoids. -/
theorem singularFundamentalGroupoid_isEquivalence {A B : TopCat.{u}} (f : A ⟶ B)
    (e : A ≃ₕ B) (h : e.toFun = f.hom) :
    (SSet.mapFundamentalGroupoid (TopCat.toSSet.map f)).IsEquivalence := by
  let g : B ⟶ A := TopCat.ofHom e.invFun
  have h₁ : Nonempty (TopCat.Homotopy (f ≫ g) (𝟙 A)) := by
    change (e.invFun.comp f.hom).Homotopic (ContinuousMap.id A)
    rw [← h]
    exact e.left_inv
  have h₂ : Nonempty (TopCat.Homotopy (g ≫ f) (𝟙 B)) := by
    change (f.hom.comp e.invFun).Homotopic (ContinuousMap.id B)
    rw [← h]
    exact e.right_inv
  have l := h₁.some.toSSet
  have r := h₂.some.toSSet
  rw [TopCat.toSSet.map_comp, TopCat.toSSet.map_id] at l r
  exact isEquivalence_mapFundamentalGroupoid_of_homotopy l r

/-- The fundamental group computed after applying the singular realization. -/
def singularRealizationπ₁ : PointedSSet.{u} ⥤ GrpCat.{u} :=
  Coskeleton.singularRealization ⋙ simplicialπ₁

/-- The unit induces the comparison from simplicial to singular monodromy. -/
def toSingularRealizationπ₁ : simplicialπ₁.{u} ⟶ singularRealizationπ₁ :=
  Functor.whiskerRight (PointedSSet.toWithUnit sSetTopAdj.unit) simplicialπ₁

/-- Singular fundamental groups of realizations invert pointed weak equivalences. -/
theorem singularRealizationπ₁_inverts :
    pointedWeakEquivalences.{u}.IsInvertedBy singularRealizationπ₁ := by
  intro X Y f hf
  obtain ⟨e, he⟩ := hf
  have : (SSet.mapFundamentalGroupoid (Coskeleton.singularRealization.map f).right).IsEquivalence :=
    singularFundamentalGroupoid_isEquivalence (SSet.toTop.map f.right) e he
  exact simplicialπ₁_isIso_of_fullyFaithful (Coskeleton.singularRealization.map f)

/-- The singular fundamental group on the pointed homotopy category. -/
def homotopySingularπ₁ : HoPointedSSet.{u} ⥤ GrpCat.{u} :=
  Localization.lift _ singularRealizationπ₁_inverts pointedHomotopyType

/-- Localization recovers the singular fundamental group of the realization. -/
def homotopySingularπ₁Iso :
    pointedHomotopyType.{u} ⋙ homotopySingularπ₁ ≅ singularRealizationπ₁ :=
  Localization.fac _ singularRealizationπ₁_inverts _

end EtaleHomotopy
