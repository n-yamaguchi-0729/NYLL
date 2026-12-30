/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.MappingPath

/-!
# Deformation retraction of the pointed mapping path space

The old source includes by constant paths and the retraction forgets
the path. Truncation of the path gives the deformation, without any
fibrancy assumption on the simplicial sets.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedPair

open SimplicialPath

variable (A : PointedPair.{u})

/-- During truncation the path still starts at the image of the original point. -/
theorem retract_condition :
    (fst A.mappingPath.right Δ[1] ≫ A.pathFst) ≫ A.hom.right =
      (A.pathSnd ▷ Δ[1] ≫ (contract A.right.right).h) ≫ start A.right.right := by
  rw [Category.assoc, A.path_condition, Category.assoc, contract_start]
  rfl

/-- The cylinder map contracting the path coordinate in the mapping path source. -/
def retractCylinder : A.mappingPath.right ⊗ Δ[1] ⟶ A.mappingPath.right :=
  A.pathLift _ _ A.retract_condition

@[reassoc]
theorem retractCylinder_fst : A.retractCylinder ≫ A.pathFst = fst _ _ ≫ A.pathFst :=
  A.pathLift_fst _ _ _

@[reassoc]
theorem retractCylinder_snd : A.retractCylinder ≫ A.pathSnd =
    A.pathSnd ▷ Δ[1] ≫ (contract A.right.right).h :=
  A.pathLift_snd _ _ _

/-- The deformation from the constant initial path to the full path. -/
def pathRetraction :
    SSet.Homotopy (A.pathFst ≫ A.pathSection.right) (𝟙 A.mappingPath.right) where
  h := A.retractCylinder
  h₀ := by
    change SSet.ι₀ ≫ A.retractCylinder = A.pathFst ≫ A.pathSection.right
    apply A.path_ext
    · rw [Category.assoc, retractCylinder_fst, ← Category.assoc, SSet.ι₀_fst,
        Category.id_comp, Category.assoc, pathSection_fst, Category.comp_id]
    · rw [Category.assoc, retractCylinder_snd, SSet.ι₀_comp_assoc,
        (contract A.right.right).h₀, Category.assoc, pathSection_snd, path_condition_assoc]
  h₁ := by
    change SSet.ι₁ ≫ A.retractCylinder = 𝟙 _
    apply A.path_ext
    · rw [Category.assoc, retractCylinder_fst, ← Category.assoc, SSet.ι₁_fst]
    · rw [Category.assoc, retractCylinder_snd, SSet.ι₁_comp_assoc,
        (contract A.right.right).h₁, Category.id_comp]
      exact Category.comp_id A.pathSnd
  rel := by
    refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
    exact False.elim z.1.property

/-- Forgetting the path is a pointed weak equivalence. -/
theorem pathProjection_weakEquivalence : pointedWeakEquivalences A.pathProjection :=
  simplicialWeakEquivalence_of_deformation A.pathSection_fst A.pathRetraction

/-- The constant path inclusion is itself a pointed weak equivalence. -/
theorem pathSection_weakEquivalence : pointedWeakEquivalences A.pathSection := by
  refine ⟨⟨(SSet.toTop.map A.pathSection.right).hom, (SSet.toTop.map A.pathFst).hom,
    ?_, ?_⟩, rfl⟩
  · change ContinuousMap.Homotopic
      (SSet.toTop.map A.pathSection.right ≫ SSet.toTop.map A.pathFst).hom
      (TopCat.Hom.hom (𝟙 (SSet.toTop.obj A.left.right)))
    rw [← SSet.toTop.map_comp, pathSection_fst, SSet.toTop.map_id]
  · have h := realizeSimplicialHomotopy A.pathRetraction
    rw [SSet.toTop.map_comp, SSet.toTop.map_id] at h
    exact ⟨h⟩

end EtaleHomotopy.PointedPair
