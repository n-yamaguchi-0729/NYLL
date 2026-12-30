/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.BasedPaths
public import Nyll.EtaleHomotopy.Relative.FinalContraction

/-!
# Contractibility of the based path space

The constant path at the distinguished vertex includes the point by a
weak equivalence, and projection to the initial endpoint factors the
marked vertex through a Kan fibration for a Kan target.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace EtaleHomotopy.SimplicialPath

variable (Y : PointedSSet.{u})

/-- The contraction of an ending path remains over the basepoint. -/
theorem basedContract_condition :
    (basedInclusion Y ▷ Δ[1] ≫ (contractFinal Y.right).h) ≫ finish Y.right =
      (fst _ _ ≫ basedVertex Y) ≫ Y.hom := by
  rw [Category.assoc, contractFinal_finish, Category.assoc, ← basedInclusion_finish]
  rfl

/-- Contract each ending path to the constant marked path. -/
def basedContractCylinder : (basedPaths Y).right ⊗ Δ[1] ⟶ (basedPaths Y).right :=
  basedLift Y _ _ (basedContract_condition Y)

theorem basedContractCylinder_inclusion :
    basedContractCylinder Y ≫ basedInclusion Y =
      basedInclusion Y ▷ Δ[1] ≫ (contractFinal Y.right).h :=
  basedLift_inclusion _ _ _ _

/-- The simplicial contraction of the based path space. -/
def basedContract :
    SSet.Homotopy (𝟙 (basedPaths Y).right) (basedVertex Y ≫ (basedPaths Y).hom) where
  h := basedContractCylinder Y
  h₀ := by
    change SSet.ι₀ ≫ basedContractCylinder Y = 𝟙 _
    apply based_ext Y
    rw [Category.assoc, basedContractCylinder_inclusion, SSet.ι₀_comp_assoc,
      (contractFinal Y.right).h₀, Category.id_comp]
    exact Category.comp_id _
  h₁ := by
    change SSet.ι₁ ≫ basedContractCylinder Y = basedVertex Y ≫ (basedPaths Y).hom
    apply based_ext Y
    rw [Category.assoc, basedContractCylinder_inclusion, SSet.ι₁_comp_assoc,
      (contractFinal Y.right).h₁, Category.assoc, basedPaths_point]
    exact basedInclusion_finish_assoc _ _
  rel := by
    refine SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z => ?_
    exact False.elim z.1.property

/-- The inclusion of the constant path at the marked vertex is a weak equivalence. -/
theorem basedPaths_weakEquivalence : simplicialWeakEquivalences (basedPaths Y).hom := by
  refine ⟨⟨(SSet.toTop.map (basedPaths Y).hom).hom, (SSet.toTop.map (basedVertex Y)).hom,
    ?_, ?_⟩, rfl⟩
  · change ContinuousMap.Homotopic
      (SSet.toTop.map (basedPaths Y).hom ≫ SSet.toTop.map (basedVertex Y)).hom
      (TopCat.Hom.hom (𝟙 (SSet.toTop.obj Δ[0])))
    rw [← SSet.toTop.map_comp, SSet.stdSimplex.ext₀
      (f := (basedPaths Y).hom ≫ basedVertex Y) (g := 𝟙 _), SSet.toTop.map_id]
  · have h := realizeSimplicialHomotopy (basedContract Y)
    rw [SSet.toTop.map_comp, SSet.toTop.map_id] at h
    exact ContinuousMap.Homotopic.symm ⟨h⟩

/-- The based path space gives a weak equivalence followed by a Kan fibration
factoring the inclusion of the marked vertex. -/
theorem basedPaths_factorization [SSet.KanComplex Y.right] :
    (basedPaths Y).hom ≫ (basedStart Y).right = Y.hom ∧
      simplicialWeakEquivalences (basedPaths Y).hom ∧ Fibration (basedStart Y).right :=
  ⟨Under.w _, basedPaths_weakEquivalence Y, inferInstance⟩

end EtaleHomotopy.SimplicialPath
