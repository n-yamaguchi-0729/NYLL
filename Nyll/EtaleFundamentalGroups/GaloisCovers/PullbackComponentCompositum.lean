/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.PullbackComponentFunctionField
public import Mathlib.FieldTheory.IntermediateField.Basic

/-! # The actual function field compositum of a connected pullback component -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry

namespace EtaleFundamentalGroups

/-- Surjectivity of the specified tensor-product map realizes the target
as the compositum of the two specified embedded fields. -/
theorem fieldRange_sup_eq_top_of_productMap_surjective
    {K L M E : Type*} [Field K] [Field L] [Field M] [Field E]
    [Algebra K L] [Algebra K M] [Algebra K E]
    (l : L →ₐ[K] E) (m : M →ₐ[K] E)
    (h : Function.Surjective (Algebra.TensorProduct.productMap l m)) :
    l.fieldRange ⊔ m.fieldRange = ⊤ := by
  let C := l.fieldRange ⊔ m.fieldRange
  apply top_unique
  intro x _
  obtain ⟨t, rfl⟩ := h x
  refine TensorProduct.inductionOn t ?_ ?_
  · intro a b
    rw [Algebra.TensorProduct.productMap_apply_tmul]
    exact C.mul_mem
      ((show l.fieldRange ≤ C from le_sup_left) ⟨a, rfl⟩)
      ((show m.fieldRange ≤ C from le_sup_right) ⟨b, rfl⟩)
  · intro a b ha hb
    rw [map_add]
    exact C.add_mem ha hb

/-- The embeddings furnished by the original two maps out of the selected
component are precisely the two factors of its function field compositum. -/
theorem pullbackComponent_fieldRange_sup_eq_top
    {X Y : Scheme}
    [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    [IsIntegral Y] [IsNormalIntegral Y] [IsLocallyNoetherian Y]
    (f : X ⟶ Y) (hf : DenseRange f)
    (W : FiniteEtale Y) [IsConnected W]
    (Z : FiniteEtale X) [IsConnected Z]
    (i : Z ⟶ (FiniteEtale.pullback f).obj W) [Mono i] :
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let : IsIntegral Z.left := isIntegral_left_of_isConnected_finiteEtale Z
    let g := FiniteEtale.pullbackComponentToOriginal f W Z i
    let hg := FiniteEtale.pullbackComponentToOriginal_denseRange f hf W Z i
    let : Algebra Y.functionField X.functionField := f.functionFieldAlgebraOfDenseRange hf
    let : Algebra Y.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
    let : Algebra X.functionField Z.left.functionField := finiteEtaleFunctionFieldAlgebra Z
    let : Algebra W.left.functionField Z.left.functionField := g.functionFieldAlgebraOfDenseRange hg
    let : Algebra Y.functionField Z.left.functionField :=
      ((algebraMap X.functionField Z.left.functionField).comp
        (algebraMap Y.functionField X.functionField)).toAlgebra
    let : IsScalarTower Y.functionField X.functionField Z.left.functionField :=
      IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower Y.functionField W.left.functionField Z.left.functionField :=
      IsScalarTower.of_algebraMap_eq'
        (FiniteEtale.pullbackComponent_functionFieldMap_compatibility f hf W Z i).symm
    (IsScalarTower.toAlgHom Y.functionField X.functionField Z.left.functionField).fieldRange ⊔
      (IsScalarTower.toAlgHom Y.functionField W.left.functionField
        Z.left.functionField).fieldRange = ⊤ := by
  intro hW hZ g hg hYX hYW hXZ hWZ hYZ hTowerX hTowerW
  exact fieldRange_sup_eq_top_of_productMap_surjective _ _
    (FiniteEtale.pullbackComponentFunctionFieldProductMap_surjective f hf W Z i)

end EtaleFundamentalGroups
