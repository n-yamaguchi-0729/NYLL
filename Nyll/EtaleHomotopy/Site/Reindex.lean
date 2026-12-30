/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.RestrictionExact

/-!
# Restricting sheaves along an indexing functor

The functor on étale opens preserves and lifts vertical covers. Restriction
of abelian sheaves is therefore exact and commutes with sheafification.
In particular this applies both to a diagonal and to a row.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {J K : Type} [SmallCategory J] [SmallCategory K]
  (X : J ⥤ Scheme.{u}) (a : K ⥤ J)

/-- View a vertical étale open over the restricted diagram as one over the full diagram. -/
def reindexOpen : EtaleOpen (a ⋙ X) ⥤ EtaleOpen X where
  obj U := ⟨a.obj U.level, U.obj⟩
  map g := ⟨a.map g.base, g.left, g.w⟩
  map_id _ := EtaleOpen.hom_ext (a.map_id _) rfl
  map_comp _ _ := EtaleOpen.hom_ext (a.map_comp _ _) rfl

theorem reindexOpen_vertical {k : K} {U V : (X.obj (a.obj k)).Etale} (g : U ⟶ V) :
    (reindexOpen X a).map ((levelInclusion (a ⋙ X) k).map g) =
      (levelInclusion X (a.obj k)).map g :=
  EtaleOpen.hom_ext (a.map_id k) rfl

/-- Reindexing commutes with the inclusion of each individual level. -/
def reindexOpenLevel (k : K) :
    levelInclusion (a ⋙ X) k ⋙ reindexOpen X a ≅ levelInclusion X (a.obj k) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro U V g
    exact (Category.comp_id _).trans ((reindexOpen_vertical X a g).trans
      (Category.id_comp _).symm))

instance : (reindexOpen X a).IsContinuous (etaleTopology (a ⋙ X)) (etaleTopology X) where
  op_comp_isSheaf_of_types F := by
    apply (isSheaf_of_types_iff_level _).mpr
    intro k
    have : (levelInclusion (a ⋙ X) k ⋙ reindexOpen X a).IsContinuous
        (X.obj (a.obj k)).smallEtaleTopology (etaleTopology X) :=
      Functor.isContinuous_of_iso (reindexOpenLevel X a k).symm _ _
    exact (levelInclusion (a ⋙ X) k ⋙ reindexOpen X a).op_comp_isSheaf_of_types
      (X.obj (a.obj k)).smallEtaleTopology _ F

instance : (reindexOpen X a).IsCocontinuous (etaleTopology (a ⋙ X)) (etaleTopology X) where
  cover_lift {U} {R} h := by
    intro x
    obtain ⟨V, g, hg, hx⟩ := (mem_etaleTopology_iff R).mp h x
    refine ⟨V, g, ?_, hx⟩
    change R ((reindexOpen X a).map ((levelInclusion (a ⋙ X) U.level).map g))
    erw [reindexOpen_vertical X a (k := U.level)]
    exact hg

variable (C : Type*) [Category* C]

/-- Restriction of sheaves along a functor between diagram indices. -/
abbrev reindexSheaf :
    Sheaf (etaleTopology X) C ⥤ Sheaf (etaleTopology (a ⋙ X)) C :=
  (reindexOpen X a).sheafPushforwardContinuous C _ _

/-- Restricting to a single level after reindexing is just restriction at its image. -/
def reindexSheafLevel (k : K) :
    reindexSheaf X a C ⋙ restrictSheaf (a ⋙ X) k C ≅ restrictSheaf X (a.obj k) C := by
  have : (levelInclusion X (a.obj k)).IsContinuous
      ((a ⋙ X).obj k).smallEtaleTopology (etaleTopology X) :=
    inferInstanceAs ((levelInclusion X (a.obj k)).IsContinuous
      (X.obj (a.obj k)).smallEtaleTopology (etaleTopology X))
  exact Functor.sheafPushforwardContinuousComp' (reindexOpenLevel X a k) C _
    (etaleTopology (a ⋙ X)) _

instance [Preadditive C] : (reindexSheaf X a C).Additive where
  map_add := by intros; rfl

instance [Limits.HasLimitsOfSize.{u, u + 1} C] : (reindexSheaf X a C).IsLeftAdjoint :=
  ((reindexOpen X a).sheafAdjunctionCocontinuous C _ _).isLeftAdjoint

instance [Limits.HasColimitsOfSize.{u, u + 1} C] [HasWeakSheafify (etaleTopology X) C] :
    (reindexSheaf X a C).IsRightAdjoint :=
  (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (reindexOpen X a) C _ _).isRightAdjoint

variable [Limits.HasLimitsOfSize.{u, u + 1} C] [HasWeakSheafify (etaleTopology X) C]
  [HasWeakSheafify (etaleTopology (a ⋙ X)) C]

/-- Restriction of a constant sheaf is canonically constant. -/
def reindexConstant (R : C) :
    (constantSheaf (etaleTopology (a ⋙ X)) C).obj R ≅
      (reindexSheaf X a C).obj ((constantSheaf (etaleTopology X) C).obj R) :=
  ((reindexOpen X a).pushforwardContinuousSheafificationCompatibility C _ _).app
    ((Functor.const _).obj R)

end EtaleHomotopy
