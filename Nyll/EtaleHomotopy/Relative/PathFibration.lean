/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.Endpoints
public import Nyll.EtaleHomotopy.Relative.MappingPath
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# The mapping path fibration

For a Kan target the pair of endpoint evaluations is a Kan fibration.
The map recording a point in the old source and the final endpoint of
its path is obtained by base change. In particular the final endpoint
map alone is a Kan fibration if the source is also Kan.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace EtaleHomotopy

namespace SimplicialPath

/-- Base changes of Kan fibrations are Kan fibrations. -/
theorem fibration_of_isPullback {P X Y Z : SSet.{u}} {a : P ⟶ X} {b : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback a b f g) [hf : Fibration f] :
    Fibration b :=
  (SSet.modelCategoryQuillen.fibration_iff _).mpr (MorphismProperty.of_isPullback h
    ((SSet.modelCategoryQuillen.fibration_iff _).mp hf))

/-- Restriction from paths to their two endpoints is a Kan fibration. -/
instance endpoints_fibration (Y : SSet.{u}) [SSet.KanComplex Y] :
    Fibration (endpoints Y) := by
  rw [endpoints_eq]
  infer_instance

/-- Projection away from a Kan factor is a Kan fibration. -/
theorem snd_fibration (X Y : SSet.{u}) [SSet.KanComplex X] : Fibration (snd X Y) := by
  have e : IsPullback (fst X Y) (snd X Y) (Limits.terminal.from X) (Limits.terminal.from Y) :=
    IsPullback.mk' (Subsingleton.elim _ _) (fun _ φ ψ => CartesianMonoidalCategory.hom_ext φ ψ)
      (fun _ a b _ => ⟨CartesianMonoidalCategory.lift a b,
        CartesianMonoidalCategory.lift_fst _ _, CartesianMonoidalCategory.lift_snd _ _⟩)
  exact fibration_of_isPullback e

end SimplicialPath

namespace PointedPair

open SimplicialPath

variable (A : PointedPair.{u})

/-- The map recording the old source and the end of the path. -/
def jointEvaluation : A.mappingPath.right ⟶ A.left.right ⊗ A.right.right :=
  CartesianMonoidalCategory.lift A.pathFst (A.pathSnd ≫ finish A.right.right)

@[reassoc]
theorem jointEvaluation_fst : A.jointEvaluation ≫ fst _ _ = A.pathFst :=
  CartesianMonoidalCategory.lift_fst _ _

@[reassoc]
theorem jointEvaluation_snd : A.jointEvaluation ≫ snd _ _ = A.pathSnd ≫ finish A.right.right :=
  CartesianMonoidalCategory.lift_snd _ _

/-- Joint evaluation is the pullback of the endpoint pair along the original map
on the first coordinate. -/
theorem isPullback_jointEvaluation :
    IsPullback A.pathSnd A.jointEvaluation (endpoints A.right.right)
      (A.hom.right ⊗ₘ 𝟙 A.right.right) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, endpoints_fst, CartesianMonoidalCategory.tensorHom_fst,
        A.jointEvaluation_fst_assoc, A.path_condition]
    · rw [Category.assoc, Category.assoc, endpoints_snd, CartesianMonoidalCategory.tensorHom_snd,
        Category.comp_id, A.jointEvaluation_snd]
  · intro T p q hs he
    exact A.path_ext (by
      rw [← A.jointEvaluation_fst, ← Category.assoc, he, Category.assoc]) hs
  · intro T a b e
    have h₀ := congrArg (· ≫ fst _ _) e
    have h₁ := congrArg (· ≫ snd _ _) e
    rw [Category.assoc, endpoints_fst, Category.assoc, CartesianMonoidalCategory.tensorHom_fst,
      ← Category.assoc] at h₀
    rw [Category.assoc, endpoints_snd, Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
      Category.comp_id] at h₁
    refine ⟨A.pathLift _ _ h₀.symm, A.pathLift_snd _ _ _, ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, jointEvaluation_fst, pathLift_fst]
    · rw [Category.assoc, jointEvaluation_snd, pathLift_snd_assoc, h₁]

/-- For a Kan target, joint evaluation is fibrant over the product. -/
instance jointEvaluation_fibration [SSet.KanComplex A.right.right] :
    Fibration A.jointEvaluation :=
  fibration_of_isPullback A.isPullback_jointEvaluation

/-- The mapping path replacement of an arrow of Kan complexes is a Kan fibration. -/
theorem pathEvaluation_fibration [SSet.KanComplex A.left.right] [SSet.KanComplex A.right.right] :
    Fibration A.pathEvaluation.right := by
  change Fibration (A.pathSnd ≫ finish A.right.right)
  rw [← A.jointEvaluation_snd]
  have := snd_fibration A.left.right A.right.right
  infer_instance

end PointedPair

end EtaleHomotopy
