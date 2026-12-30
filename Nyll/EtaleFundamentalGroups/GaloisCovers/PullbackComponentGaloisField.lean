/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.PullbackComponentCompositum
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FunctionField
public import Mathlib.FieldTheory.Galois.GaloisClosure

/-! # The specified component of the pullback has a Galois compositum field -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry

namespace EtaleFundamentalGroups

/-- An actual compositum of two Galois field embeddings is Galois over the base. -/
theorem isGalois_of_fieldRange_sup_eq_top
    {K L M E : Type*} [Field K] [Field L] [Field M] [Field E]
    [Algebra K L] [Algebra K M] [Algebra K E] [IsGalois K L] [IsGalois K M]
    (l : L →ₐ[K] E) (m : M →ₐ[K] E) (h : l.fieldRange ⊔ m.fieldRange = ⊤) :
    IsGalois K E := by
  let : IsGalois K l.fieldRange := IsGalois.of_algEquiv l.equivFieldRange
  let : IsGalois K m.fieldRange := IsGalois.of_algEquiv m.equivFieldRange
  have hGalois : IsGalois K ↑(l.fieldRange ⊔ m.fieldRange) := inferInstance
  rw [h] at hGalois
  exact isGalois_iff_isGalois_top.mp hGalois

/-- The function field of any original connected component of the pullback
of two Galois covers is Galois over their original base function field. -/
theorem pullbackComponent_isGalois_functionField
    {X : Scheme} [IsIntegral X] [IsNormalIntegral X] [IsLocallyNoetherian X]
    (A W : FiniteEtale X) [IsGalois A] [IsGalois W]
    (Z : FiniteEtale A.left) [IsConnected Z]
    (i : Z ⟶ (FiniteEtale.pullback A.hom).obj W) [Mono i] :
    let : IsIntegral A.left := isIntegral_left_of_isConnected_finiteEtale A
    let : IsNormalIntegral A.left := isNormalIntegral_left_of_isConnected_finiteEtale A
    let : IsLocallyNoetherian A.left := isLocallyNoetherian_left_finiteEtale A
    let : IsIntegral Z.left := isIntegral_left_of_isConnected_finiteEtale Z
    let : Algebra X.functionField A.left.functionField := finiteEtaleFunctionFieldAlgebra A
    let : Algebra A.left.functionField Z.left.functionField := finiteEtaleFunctionFieldAlgebra Z
    let : Algebra X.functionField Z.left.functionField :=
      ((algebraMap A.left.functionField Z.left.functionField).comp
        (algebraMap X.functionField A.left.functionField)).toAlgebra
    IsGalois X.functionField Z.left.functionField := by
  intro hA hANormal hANoetherian hZ hXA hAZ hXZ
  let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
  let : Algebra X.functionField W.left.functionField := finiteEtaleFunctionFieldAlgebra W
  let f : A.left ⟶ X := A.hom
  let hf : DenseRange f := finiteEtale_hom_denseRange_of_isConnected A
  let g := FiniteEtale.pullbackComponentToOriginal f W Z i
  let hg := FiniteEtale.pullbackComponentToOriginal_denseRange f hf W Z i
  let : Algebra W.left.functionField Z.left.functionField := g.functionFieldAlgebraOfDenseRange hg
  let : IsScalarTower X.functionField A.left.functionField Z.left.functionField :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower X.functionField W.left.functionField Z.left.functionField :=
    IsScalarTower.of_algebraMap_eq' <|
      (IsScalarTower.algebraMap_eq X.functionField A.left.functionField Z.left.functionField).trans
        (FiniteEtale.pullbackComponent_functionFieldMap_compatibility f hf W Z i).symm
  let : IsGalois X.functionField A.left.functionField :=
    isGalois_functionField_of_isGalois_finiteEtale A inferInstance
  let : IsGalois X.functionField W.left.functionField :=
    isGalois_functionField_of_isGalois_finiteEtale W inferInstance
  exact isGalois_of_fieldRange_sup_eq_top _ _
    (pullbackComponent_fieldRange_sup_eq_top f hf W Z i)

end EtaleFundamentalGroups
