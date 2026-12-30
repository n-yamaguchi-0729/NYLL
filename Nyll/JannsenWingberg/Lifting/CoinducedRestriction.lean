/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Topology.ContinuousCorestriction
public import Nyll.GaloisCohomology.Topology.ContinuousShapiro
public import Nyll.GaloisCohomology.Topology.DiscreteOriginalH2Naturality

/-! # Degree-two restriction for retracts of open coinduction -/

public section

namespace JannsenWingberg

open CategoryTheory ContinuousCohomology TopRep

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

local notation "ι" U:arg => ProCGroups.ContinuousMonoidHom.subtype (OpenSubgroup.toSubgroup U)

private theorem map_openRestriction (U : OpenSubgroup G) (B : TopRep.{u} ℤ G)
    {A : TopRep.{u} ℤ (↥U.toSubgroup)} (e : res (ι U).toMonoidHom B ⟶ A)
    (x : continuousCohomology 2 B) :
    map (ContinuousMonoidHom.id (↥U.toSubgroup)) e 2 (openRestriction B U 2 x) = map (ι U) e 2 x :=
  map_comp_eq_apply (ι U) (ContinuousMonoidHom.id (↥U.toSubgroup)) (ι U)
    (𝟙 _) e e (fun _ => rfl) (fun _ => rfl) 2 x

private theorem openShapiroRestriction_map (U : OpenSubgroup G)
    (A : TopRep.{u} ℤ (↥U.toSubgroup)) (B : TopRep.{u} ℤ G)
    (f : B ⟶ openCoinduced U A) (x : continuousCohomology 2 B) :
    openShapiroRestriction U A 2 (map (ContinuousMonoidHom.id G) f 2 x) =
      map (ι U) ((resFunctor (ι U).toMonoidHom).map f ≫ openCoinducedEval U A) 2 x :=
  map_comp_eq_apply (ContinuousMonoidHom.id G) (ι U) (ι U) f (openCoinducedEval U A)
    ((resFunctor (ι U).toMonoidHom).map f ≫ openCoinducedEval U A) (fun _ => rfl) (fun _ => rfl) 2 x

private theorem h2_map_leftInverse_of_retraction {B C : TopRep.{u} ℤ G} (f : B ⟶ C) (g : C ⟶ B)
    (h : f ≫ g = 𝟙 B) : Function.LeftInverse
      (map (ContinuousMonoidHom.id G) g 2) (map (ContinuousMonoidHom.id G) f 2) := by
  let I := ContinuousMonoidHom.id G
  intro x
  have hMap := congrArg (fun k : B ⟶ B => map I k 2) h
  exact (map_id_comp_apply B C f g 2 x).trans
    ((ConcreteCategory.congr_hom hMap x).trans (ConcreteCategory.congr_hom (map_id B 2) x))

/-- Restriction in degree two is injective for any coefficient that is a retract of an
open coinduced coefficient. -/
theorem openRestriction_two_injective_of_coinduced_retract [CompactSpace G] (U : OpenSubgroup G)
    (A : TopRep.{u} ℤ (↥U.toSubgroup)) (B : TopRep.{u} ℤ G)
    (f : B ⟶ openCoinduced U A) (g : openCoinduced U A ⟶ B) (h : f ≫ g = 𝟙 B) :
    Function.Injective (openRestriction B U 2) := by
  intro x y hxy
  let e : res (ι U).toMonoidHom B ⟶ A :=
    (resFunctor (ι U).toMonoidHom).map f ≫ openCoinducedEval U A
  have hShapiro := (openShapiroRestriction_map U A B f x).trans (map_openRestriction U B e x).symm
  have hShapiro' := (openShapiroRestriction_map U A B f y).trans (map_openRestriction U B e y).symm
  have he := congrArg (map (ContinuousMonoidHom.id (↥U.toSubgroup)) e 2) hxy
  exact (h2_map_leftInverse_of_retraction f g h).injective (openShapiroRestriction_injective_two U A
    (hShapiro.trans (he.trans hShapiro'.symm)))

end JannsenWingberg
