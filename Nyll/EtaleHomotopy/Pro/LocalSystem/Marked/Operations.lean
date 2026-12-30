/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Cover.PullSequence

/-!
# Operations on local cohomology classes

Change of coefficients is functorial. Pullback is contravariant and
commutes with this change of coefficients on cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology HomologicalComplex

universe u

namespace EtaleHomotopy.LocalSystem

variable {X Y Z : SSet.{u}}

/-- Cohomology in one degree, covariant in the local coefficient system. -/
def cohomologyFunctor (X : SSet.{u}) (q : ℕ) :
    LocalSystem X AddCommGrpCat.{u} ⥤ AddCommGrpCat.{u} :=
  cosimplicialFunctor X _ ⋙ alternatingCofaceMapComplex _ ⋙
    homologyFunctor _ (ComplexShape.up ℕ) q

variable (q : ℕ)

/-- The homomorphism on cohomology obtained by pulling back simplices and coefficients. -/
def pullCohomology (L : LocalSystem Y AddCommGrpCat.{u}) (f : X ⟶ Y) :
    (cohomologyFunctor Y q).obj L ⟶ (cohomologyFunctor X q).obj (L.pullback f) :=
  homologyMap (L.pullCochains f) q

theorem pullCohomology_id (L : LocalSystem X AddCommGrpCat.{u}) :
    L.pullCohomology q (𝟙 X) = 𝟙 _ := by
  unfold pullCohomology pullCochains
  erw [L.pull_id, CategoryTheory.Functor.map_id, homologyMap_id]
  rfl

theorem pullCohomology_comp (L : LocalSystem Z AddCommGrpCat.{u}) (f : X ⟶ Y) (g : Y ⟶ Z) :
    L.pullCohomology q (f ≫ g) = L.pullCohomology q g ≫ (L.pullback g).pullCohomology q f := by
  unfold pullCohomology pullCochains
  erw [pull_comp, Functor.map_comp, homologyMap_comp]
  rfl

@[reassoc]
theorem pullCohomology_naturality {L K : LocalSystem Y AddCommGrpCat.{u}} (e : L ⟶ K)
    (f : X ⟶ Y) :
    (cohomologyFunctor Y q).map e ≫ K.pullCohomology q f =
      L.pullCohomology q f ≫ (cohomologyFunctor X q).map ((pullbackFunctor _ f).map e) := by
  change homologyMap (changeCochains e) q ≫ homologyMap (K.pullCochains f) q =
    homologyMap (L.pullCochains f) q ≫ homologyMap (changeCochains _) q
  rw [← homologyMap_comp, ← homologyMap_comp, pullCochains_change]
  rfl

end EtaleHomotopy.LocalSystem
