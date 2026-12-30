/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.DominantPreimmersionPullback
public import Nyll.SchemeTheory.FiniteEtale.DensePullback
public import Nyll.EtaleFundamentalGroups.GaloisCovers.ConnectedBaseChange
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap

/-!
# Automorphisms of the generic pullback of a Galois cover

Pullback to the generic point preserves the full deck-transformation group
of a finite-etale Galois cover over a normal integral locally Noetherian
scheme.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits MorphismProperty
open CategoryTheory.PreGaloisCategory
open AlgebraicGeometry

namespace EtaleFundamentalGroups

universe u

/-- The generic-point morphism has dense image. -/
theorem genericExtensionMorphism_self_isDominant
    (X : Scheme.{u}) [IsIntegral X] :
    IsDominant (X.genericExtensionMorphism X.functionField) := by
  unfold Scheme.genericExtensionMorphism
  rw [show CommRingCat.ofHom
      (algebraMap X.functionField X.functionField) = 𝟙 _ from rfl,
    Spec.map_id, Category.id_comp]
  exact isDominant_fromSpecStalk_genericPoint X

/-- The generic-point morphism is a preimmersion. -/
theorem genericExtensionMorphism_self_isPreimmersion
    (X : Scheme.{u}) [IsIntegral X] :
    IsPreimmersion (X.genericExtensionMorphism X.functionField) := by
  rw [Scheme.genericExtensionMorphism]
  let : IsPreimmersion
      (Spec.map (CommRingCat.ofHom
        (algebraMap X.functionField X.functionField))) := by
    have h : CommRingCat.ofHom
        (algebraMap X.functionField X.functionField) =
        𝟙 (CommRingCat.of X.functionField) := by
      ext x
      exact Algebra.algebraMap_self_apply x
    rw [h]
    infer_instance
  infer_instance

/-- Pullback to the generic point induces the canonical multiplicative
equivalence from global deck transformations to generic deck
transformations. -/
noncomputable def finiteEtaleAutGenericPullbackMulEquiv
    {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    [IsLocallyNoetherian X]
    (Z : FiniteEtale X) (hZ : IsGalois Z) :
    let eta := X.genericExtensionMorphism X.functionField
    Aut Z ≃* Aut ((FiniteEtale.pullback eta).obj Z) := by
  intro eta
  have : IsDominant eta := genericExtensionMorphism_self_isDominant X
  have : IsPreimmersion eta := genericExtensionMorphism_self_isPreimmersion X
  have : IsGalois Z := hZ
  have : IsConnected ((FiniteEtale.pullback eta).obj Z) :=
    FiniteEtale.pullback_obj_isConnected_of_isPreimmersion_of_isDominant eta Z
  exact MulEquiv.ofBijective ((FiniteEtale.pullback eta).mapAut Z)
    (isGalois_pullback_and_bijective_mapAut_of_dominant eta Z).2

@[simp]
theorem finiteEtaleAutGenericPullbackMulEquiv_apply
    {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    [IsLocallyNoetherian X]
    (Z : FiniteEtale X) (hZ : IsGalois Z) (sigma : Aut Z) :
    finiteEtaleAutGenericPullbackMulEquiv Z hZ sigma =
      Aut.of ((FiniteEtale.pullback
        (X.genericExtensionMorphism X.functionField)).mapIso sigma.asIso) := by
  rfl

end EtaleFundamentalGroups

end
