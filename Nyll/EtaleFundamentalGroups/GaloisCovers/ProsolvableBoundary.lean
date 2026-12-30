module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenImmersionPullbackModel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective
public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualCore

/-!
# Prosolvable comparison across divisor complements

This file assembles the group-theoretic endpoint of the boundary argument
from actual finite-etale extension objects on the open-normal pullback models.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.PreGaloisCategory
open ProCGroups.FiniteStepSolvableQuotients
open scoped ProCGroupsSolvableQuotients

namespace AlgebraicGeometry.FiniteEtale

universe u

/-- Actual extensions of all finite abelian covers over the geometric
open-normal pullback models identify the maximal prosolvable quotients across
the boundary complement. -/
noncomputable def prosolvableBoundaryEquivOfPullbackModelExtensions
    {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    [IsLocallyNoetherian X]
    (D : X.EffectiveCartierDivisor)
    [ConnectedSpace D.val.supportComplement]
    {Omega : Type u} [Field Omega] [IsSepClosed Omega]
    (xi : Spec (.of Omega) ⟶ D.val.supportComplement)
    (extend : ∀
      (U : OpenNormalSubgroup
        π₁ᵉᵗ(xi ≫ D.val.supportComplement.ι))
      (W : FiniteEtale
        (openNormalPullbackModel D.val.supportComplement.ι xi U).sourceScheme)
      (_hW : IsGalois W),
      IsMulCommutative (Aut W) →
        Σ Z : FiniteEtale
          (openNormalPullbackModel D.val.supportComplement.ι xi U).targetScheme,
          (pullback
            (openNormalPullbackModel D.val.supportComplement.ι xi U).hom).obj Z ≅ W) :
    (π₁ᵉᵗ(xi) ⧸ ProCGroups.ProC.proCResidualCore
        ProCGroups.FiniteGroupClass.solvable π₁ᵉᵗ(xi)) ≃ₜ*
      (π₁ᵉᵗ(xi ≫ D.val.supportComplement.ι) ⧸
        ProCGroups.ProC.proCResidualCore ProCGroups.FiniteGroupClass.solvable
          π₁ᵉᵗ(xi ≫ D.val.supportComplement.ι)) := by
  letI : IsIntegral D.val.supportComplement :=
    isIntegral_of_isOpenImmersion D.val.supportComplement.ι
  letI : ConnectedSpace X := inferInstance
  letI : ConnectedSpace D.val.supportComplement := inferInstance
  let f := fundamentalGroupHom D.val.supportComplement.ι xi
  have hsurjective : Function.Surjective f :=
    fundamentalGroupHom_surjective_of_isOpenImmersion
      D.val.supportComplement.ι xi
  have hkill : OpenNormalFiniteDiscreteAbelianMapsKillKernel f :=
    fundamentalGroupHom_openNormalFiniteDiscreteAbelianMapsKillKernel_of_pullbackModel_extensions
      D.val.supportComplement.ι xi extend
  have hab : OpenNormalAbelianizationInjective f :=
    openNormalAbelianizationInjective_of_finiteDiscreteAbelianMapsKillKernel
      f hsurjective hkill
  exact prosolvableResidualQuotientContinuousMulEquiv
    f hsurjective hab

end AlgebraicGeometry.FiniteEtale
