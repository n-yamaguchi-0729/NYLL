/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.Compositum
public import Nyll.EtaleFundamentalGroups.GenericTensor.ActualCompositumComponent
public import Nyll.EtaleFundamentalGroups.Kummer.UnitAbsorption.HigherRadicalActualFactor

/-!
# The lower unit factor inside the higher actual component

DVR unit absorption selects a literal integral factor `Cq` over the
ramification-index root ring `Rₑ`.  A prescribed larger root determines a
specific extension `K'` of the lower radical field.  This file records the
maximal generic component of `K' ⊗[Rₑ] Cq` whose quotient is the actual
higher compositum.  The construction consumes the sourced
`HigherRadicalUnitFactorData`; it does not choose a second unit factor.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

open Polynomial
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

universe u v w x

/-- The target compositum is finite-dimensional over the lower radical field. -/
theorem finiteDimensional_lowerCompositum
    {K : Type u} {L Omega : Type v}
    [Field K] [Field L] [Field Omega]
    [Algebra K L] [Algebra L Omega] [Algebra K Omega]
    [IsScalarTower K L Omega] [FiniteDimensional K L]
    (e N : ℕ) (beta : Omega) :
    let F := lowerRadicalField (K := K) e N beta
    let E := targetCompositumOverLowerRadical
      (K := K) (L := L) e N beta
    FiniteDimensional F E := by
  intro F
  let Limage : IntermediateField K Omega :=
    (IsScalarTower.toAlgHom K L Omega).fieldRange
  let E := targetCompositumOverLowerRadical
    (K := K) (L := L) e N beta
  let : FiniteDimensional K Limage :=
    Module.Finite.equiv
      (IsScalarTower.toAlgHom K L Omega).equivFieldRange.toLinearEquiv
  let eSupE : (Limage ⊔ F : IntermediateField K Omega) ≃ₐ[F] E :=
    { toFun := fun z ↦ ⟨z.val, z.property⟩
      invFun := fun z ↦ ⟨z.val, z.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' _ _ := rfl }
  let : FiniteDimensional F
      (Limage ⊔ F : IntermediateField K Omega) :=
    DiscreteValuationField.FieldCompositum.finiteDimensional_sup_over_right_of_left
      Limage F
  exact Module.Finite.equiv eSupE.toLinearEquiv

/-- The maximal ideal selecting the actual higher compositum from the same
lower unit factor used by the DVR absorption construction. -/
noncomputable def lowerUnitFactorHigherGenericComponentIdeal
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (base : DVF.{u, w} K) (target : DVF.{v, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.valuationSubring target.valuationSubring]
    (varpi : base.valuationSubring)
    (pi : target.valuationSubring) (N : ℕ)
    (beta : AlgebraicClosure L)
    (he : 0 < ramificationIndex base target)
    (hvarpiPrime : Prime varpi)
    (halphaPow :
      (beta ^ (N / ramificationIndex base target)) ^
          ramificationIndex base target =
        algebraMap K (AlgebraicClosure L) (varpi : K))
    (factor : HigherRadicalUnitFactorData base target varpi pi N beta) :
    let V := base.valuationSubring
    let e := ramificationIndex base target
    let alpha : AlgebraicClosure L := beta ^ (N / e)
    let Rₑ := AdjoinRoot (X ^ e - C varpi)
    let Cq := AdjoinRoot factor.q
    let F : IntermediateField K (AlgebraicClosure L) :=
      IntermediateField.adjoin K ({alpha} : Set (AlgebraicClosure L))
    let K' : IntermediateField F (AlgebraicClosure L) :=
      higherRadicalFieldOverLower (K := K) e N beta
    let : IsFractionRing V K := base.valuationSubring_isFractionRing
    let : IsIntegrallyClosed V := base.valuationSubring_isIntegrallyClosed
    let : Algebra V F :=
      ((algebraMap K F).comp (algebraMap V K)).toAlgebra
    let : IsScalarTower V K F := IsScalarTower.of_algebraMap_eq' rfl
    let eRₑ : (K ⊗[V] Rₑ) ≃ₐ[K] F :=
      pureRadicalGenericFiberAlgEquiv he varpi hvarpiPrime alpha halphaPow
    let : Algebra Rₑ F :=
      (genericFiberRightAlgHom eRₑ).toRingHom.toAlgebra
    let : Algebra Rₑ Cq :=
      factor.radicalToUnitFactor.toRingHom.toAlgebra
    let : Algebra Rₑ K' :=
      ((algebraMap F K').comp (algebraMap Rₑ F)).toAlgebra
    let : IsScalarTower Rₑ F K' :=
      IsScalarTower.of_algebraMap_eq' rfl
    Ideal (K' ⊗[Rₑ] Cq) := by
  intro V e alpha Rₑ Cq F
  let E : IntermediateField F (AlgebraicClosure L) :=
    targetCompositumOverLowerRadical (K := K) (L := L) e N beta
  intro K' sharedOwner15 sharedOwner16 sharedOwner17 sharedOwner18 eRₑ sharedOwner19 sharedOwner20
    sharedOwner21 sharedOwner22
  let eGeneric : (F ⊗[Rₑ] Cq) ≃ₐ[F] E :=
    lowerUnitFactorGenericFiberAlgEquiv
      base target varpi pi N beta he hvarpiPrime halphaPow factor
  exact actualCompositumGenericComponentIdeal E K' eGeneric

/-- The selected component ideal is the kernel of the native actual-compositum
map built from the same prescribed lower factor and its generic coordinate. -/
theorem lowerUnitFactorHigherGenericComponentIdeal_eq_actualCompositum
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (base : DVF.{u, w} K) (target : DVF.{v, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.valuationSubring target.valuationSubring]
    (varpi : base.valuationSubring)
    (pi : target.valuationSubring) (N : ℕ)
    (beta : AlgebraicClosure L)
    (he : 0 < ramificationIndex base target)
    (hvarpiPrime : Prime varpi)
    (halphaPow :
      (beta ^ (N / ramificationIndex base target)) ^
          ramificationIndex base target =
        algebraMap K (AlgebraicClosure L) (varpi : K))
    (factor : HigherRadicalUnitFactorData base target varpi pi N beta) :
    let V := base.valuationSubring
    let e := ramificationIndex base target
    let alpha : AlgebraicClosure L := beta ^ (N / e)
    let Rₑ := AdjoinRoot (X ^ e - C varpi)
    let Cq := AdjoinRoot factor.q
    let F : IntermediateField K (AlgebraicClosure L) :=
      IntermediateField.adjoin K ({alpha} : Set (AlgebraicClosure L))
    let E : IntermediateField F (AlgebraicClosure L) :=
      targetCompositumOverLowerRadical (K := K) (L := L) e N beta
    let K' : IntermediateField F (AlgebraicClosure L) :=
      higherRadicalFieldOverLower (K := K) e N beta
    let : IsFractionRing V K := base.valuationSubring_isFractionRing
    let : IsIntegrallyClosed V := base.valuationSubring_isIntegrallyClosed
    let : Algebra V F :=
      ((algebraMap K F).comp (algebraMap V K)).toAlgebra
    let : IsScalarTower V K F := IsScalarTower.of_algebraMap_eq' rfl
    let eRₑ : (K ⊗[V] Rₑ) ≃ₐ[K] F :=
      pureRadicalGenericFiberAlgEquiv he varpi hvarpiPrime alpha halphaPow
    let : Algebra Rₑ F :=
      (genericFiberRightAlgHom eRₑ).toRingHom.toAlgebra
    let : Algebra Rₑ Cq :=
      factor.radicalToUnitFactor.toRingHom.toAlgebra
    let : Algebra Rₑ K' :=
      ((algebraMap F K').comp (algebraMap Rₑ F)).toAlgebra
    let : IsScalarTower Rₑ F K' :=
      IsScalarTower.of_algebraMap_eq' rfl
    let eGeneric : (F ⊗[Rₑ] Cq) ≃ₐ[F] E :=
      lowerUnitFactorGenericFiberAlgEquiv
        base target varpi pi N beta he hvarpiPrime halphaPow factor
    lowerUnitFactorHigherGenericComponentIdeal
        base target varpi pi N beta he hvarpiPrime halphaPow factor =
      actualCompositumGenericComponentIdeal E K' eGeneric := by
  intro V e alpha Rₑ Cq F E K' hFrac hClosed algVF towerVKF eRₑ
    algReF algReCq algReKprime towerReFKprime eGeneric
  rfl

/-- The lower-factor component ideal is maximal. -/
theorem lowerUnitFactorHigherGenericComponentIdeal_isMaximal
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (base : DVF.{u, w} K) (target : DVF.{v, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.valuationSubring target.valuationSubring]
    (varpi : base.valuationSubring)
    (pi : target.valuationSubring) (N : ℕ)
    (beta : AlgebraicClosure L)
    (he : 0 < ramificationIndex base target)
    (hvarpiPrime : Prime varpi)
    (halphaPow :
      (beta ^ (N / ramificationIndex base target)) ^
          ramificationIndex base target =
        algebraMap K (AlgebraicClosure L) (varpi : K))
    (factor : HigherRadicalUnitFactorData base target varpi pi N beta) :
    let V := base.valuationSubring
    let e := ramificationIndex base target
    let alpha : AlgebraicClosure L := beta ^ (N / e)
    let Rₑ := AdjoinRoot (X ^ e - C varpi)
    let Cq := AdjoinRoot factor.q
    let F : IntermediateField K (AlgebraicClosure L) :=
      IntermediateField.adjoin K ({alpha} : Set (AlgebraicClosure L))
    let K' : IntermediateField F (AlgebraicClosure L) :=
      higherRadicalFieldOverLower (K := K) e N beta
    let : IsFractionRing V K := base.valuationSubring_isFractionRing
    let : IsIntegrallyClosed V := base.valuationSubring_isIntegrallyClosed
    let : Algebra V F :=
      ((algebraMap K F).comp (algebraMap V K)).toAlgebra
    let : IsScalarTower V K F := IsScalarTower.of_algebraMap_eq' rfl
    let eRₑ : (K ⊗[V] Rₑ) ≃ₐ[K] F :=
      pureRadicalGenericFiberAlgEquiv he varpi hvarpiPrime alpha halphaPow
    let : Algebra Rₑ F :=
      (genericFiberRightAlgHom eRₑ).toRingHom.toAlgebra
    let : Algebra Rₑ Cq :=
      factor.radicalToUnitFactor.toRingHom.toAlgebra
    let : Algebra Rₑ K' :=
      ((algebraMap F K').comp (algebraMap Rₑ F)).toAlgebra
    let : IsScalarTower Rₑ F K' :=
      IsScalarTower.of_algebraMap_eq' rfl
    (lowerUnitFactorHigherGenericComponentIdeal
      base target varpi pi N beta he hvarpiPrime halphaPow factor).IsMaximal := by
  intro V e alpha Rₑ Cq F K' sharedOwner1 sharedOwner2 sharedOwner3 sharedOwner4 eRₑ sharedOwner5
    sharedOwner6 sharedOwner7 sharedOwner8
  let E : IntermediateField F (AlgebraicClosure L) :=
    targetCompositumOverLowerRadical (K := K) (L := L) e N beta
  let : FiniteDimensional K L := finiteDimensional_targetField base target
  let : FiniteDimensional F E := finiteDimensional_lowerCompositum e N beta
  let eGeneric : (F ⊗[Rₑ] Cq) ≃ₐ[F] E :=
    lowerUnitFactorGenericFiberAlgEquiv
      base target varpi pi N beta he hvarpiPrime halphaPow factor
  change (actualCompositumGenericComponentIdeal E K' eGeneric).IsMaximal
  exact actualCompositumGenericComponentIdeal_isMaximal E K' eGeneric

/-- The quotient selected from the higher generic fibre is canonically the
actual higher compositum. -/
noncomputable def lowerUnitFactorHigherGenericComponentAlgEquiv
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (base : DVF.{u, w} K) (target : DVF.{v, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.valuationSubring target.valuationSubring]
    (varpi : base.valuationSubring)
    (pi : target.valuationSubring) (N : ℕ)
    (beta : AlgebraicClosure L)
    (he : 0 < ramificationIndex base target)
    (hvarpiPrime : Prime varpi)
    (halphaPow :
      (beta ^ (N / ramificationIndex base target)) ^
          ramificationIndex base target =
        algebraMap K (AlgebraicClosure L) (varpi : K))
    (factor : HigherRadicalUnitFactorData base target varpi pi N beta) :
    let V := base.valuationSubring
    let e := ramificationIndex base target
    let alpha : AlgebraicClosure L := beta ^ (N / e)
    let Rₑ := AdjoinRoot (X ^ e - C varpi)
    let Cq := AdjoinRoot factor.q
    let F : IntermediateField K (AlgebraicClosure L) :=
      IntermediateField.adjoin K ({alpha} : Set (AlgebraicClosure L))
    let E : IntermediateField F (AlgebraicClosure L) :=
      targetCompositumOverLowerRadical (K := K) (L := L) e N beta
    let K' : IntermediateField F (AlgebraicClosure L) :=
      higherRadicalFieldOverLower (K := K) e N beta
    let M : IntermediateField F (AlgebraicClosure L) := E ⊔ K'
    let : IsFractionRing V K := base.valuationSubring_isFractionRing
    let : IsIntegrallyClosed V := base.valuationSubring_isIntegrallyClosed
    let : Algebra V F :=
      ((algebraMap K F).comp (algebraMap V K)).toAlgebra
    let : IsScalarTower V K F := IsScalarTower.of_algebraMap_eq' rfl
    let eRₑ : (K ⊗[V] Rₑ) ≃ₐ[K] F :=
      pureRadicalGenericFiberAlgEquiv he varpi hvarpiPrime alpha halphaPow
    let : Algebra Rₑ F :=
      (genericFiberRightAlgHom eRₑ).toRingHom.toAlgebra
    let : Algebra Rₑ Cq :=
      factor.radicalToUnitFactor.toRingHom.toAlgebra
    let : Algebra Rₑ K' :=
      ((algebraMap F K').comp (algebraMap Rₑ F)).toAlgebra
    let : IsScalarTower Rₑ F K' :=
      IsScalarTower.of_algebraMap_eq' rfl
    let I : Ideal (K' ⊗[Rₑ] Cq) := lowerUnitFactorHigherGenericComponentIdeal
      base target varpi pi N beta he hvarpiPrime halphaPow factor
    @AlgEquiv K' ((K' ⊗[Rₑ] Cq) ⧸ I) M _ _ _ _
      (Ideal.Quotient.algebra K' (I := I)).toSMul
      (DiscreteValuationField.FieldCompositum.supRightAlgebra E K').toSMul := by
  intro V e alpha Rₑ Cq F E K' M hFrac hClosed algVF towerVKF eRₑ
    algReF algReCq algReKprime towerReFKprime I
  let : FiniteDimensional K L := finiteDimensional_targetField base target
  let : FiniteDimensional F E := finiteDimensional_lowerCompositum e N beta
  let eGeneric : (F ⊗[Rₑ] Cq) ≃ₐ[F] E :=
    lowerUnitFactorGenericFiberAlgEquiv
      base target varpi pi N beta he hvarpiPrime halphaPow factor
  exact actualCompositumGenericComponentAlgEquiv E K' eGeneric

/-- The generic lower-factor comparison sends its distinguished integral
root to the unit-absorption root in the common algebraic closure. -/
theorem lowerUnitFactorGenericFiberAlgEquiv_root_coe
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (base : DVF.{u, w} K) (target : DVF.{v, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.valuationSubring target.valuationSubring]
    (varpi : base.valuationSubring)
    (pi : target.valuationSubring) (N : ℕ)
    (beta : AlgebraicClosure L)
    (he : 0 < ramificationIndex base target)
    (hvarpiPrime : Prime varpi)
    (halphaPow :
      (beta ^ (N / ramificationIndex base target)) ^
          ramificationIndex base target =
        algebraMap K (AlgebraicClosure L) (varpi : K))
    (factor : HigherRadicalUnitFactorData base target varpi pi N beta) :
    let V := base.valuationSubring
    let e := ramificationIndex base target
    let alpha : AlgebraicClosure L := beta ^ (N / e)
    let Rₑ := AdjoinRoot (X ^ e - C varpi)
    let Cq := AdjoinRoot factor.q
    let F : IntermediateField K (AlgebraicClosure L) :=
      IntermediateField.adjoin K ({alpha} : Set (AlgebraicClosure L))
    let E : IntermediateField F (AlgebraicClosure L) :=
      targetCompositumOverLowerRadical (K := K) (L := L) e N beta
    let : IsFractionRing V K := base.valuationSubring_isFractionRing
    let : IsIntegrallyClosed V := base.valuationSubring_isIntegrallyClosed
    let : Algebra V F :=
      ((algebraMap K F).comp (algebraMap V K)).toAlgebra
    let : IsScalarTower V K F := IsScalarTower.of_algebraMap_eq' rfl
    let eRₑ : (K ⊗[V] Rₑ) ≃ₐ[K] F :=
      pureRadicalGenericFiberAlgEquiv he varpi hvarpiPrime alpha halphaPow
    let : Algebra Rₑ F :=
      (genericFiberRightAlgHom eRₑ).toRingHom.toAlgebra
    let : Algebra Rₑ Cq :=
      factor.radicalToUnitFactor.toRingHom.toAlgebra
    (((lowerUnitFactorGenericFiberAlgEquiv
        base target varpi pi N beta he hvarpiPrime halphaPow factor)
      (1 ⊗ₜ[Rₑ] AdjoinRoot.root factor.q) : E) :
        AlgebraicClosure L) = factor.delta := by
  simp only [lowerUnitFactorGenericFiberAlgEquiv, finiteGenericFiberAlgEquiv_tmul,
    map_one, one_mul]
  change (((adjoinRootGenericFactorAlgEquiv factor.q factor.unitFactorEquiv)
    (1 ⊗ₜ[target.valuationSubring] AdjoinRoot.root factor.q) :
      IntermediateField.adjoin L ({factor.delta} : Set (AlgebraicClosure L))) :
        AlgebraicClosure L) = factor.delta
  rw [adjoinRootGenericFactorAlgEquiv_tmul_root, factor.unitFactor_root]
  rfl

/-- Compute a tensor coordinate after the quotient identification in the
small generic context, before specializing its rings to the radical tower. -/
private theorem quotientComparison_tmul_right_coe
    {A : Type u} {T : Type v} {F : Type w} {Omega : Type x}
    [CommRing A] [CommRing T] [Algebra A T]
    [Field F] [Algebra A F] [Field Omega] [Algebra F Omega]
    (E K' : IntermediateField F Omega)
    [Algebra A K'] [IsScalarTower A F K'] [FiniteDimensional F E]
    (eGeneric : (F ⊗[A] T) ≃ₐ[F] E)
    (c : T) :
    (((actualCompositumGenericComponentAlgEquiv E K' eGeneric)
        (Ideal.Quotient.mk (actualCompositumGenericComponentIdeal E K' eGeneric)
          (1 ⊗ₜ[A] c)) : (E ⊔ K' : IntermediateField F Omega)) : Omega) =
      ((eGeneric (1 ⊗ₜ[A] c) : E) : Omega) := by
  rw [actualCompositumGenericComponentAlgEquiv_mk,
    actualCompositumGenericComponentMap_tmul_right_coe]

/-- The quotient equivalence retains the distinguished root coordinate of
the exact lower unit factor used by the absorption construction. -/
theorem lowerUnitFactorHigherGenericComponentAlgEquiv_root_coe
    {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L]
    (base : DVF.{u, w} K) (target : DVF.{v, x} L)
    [base.valuation.HasExtension target.valuation]
    [Module.Finite base.valuationSubring target.valuationSubring]
    (varpi : base.valuationSubring)
    (pi : target.valuationSubring) (N : ℕ)
    (beta : AlgebraicClosure L)
    (he : 0 < ramificationIndex base target)
    (hvarpiPrime : Prime varpi)
    (halphaPow :
      (beta ^ (N / ramificationIndex base target)) ^
          ramificationIndex base target =
        algebraMap K (AlgebraicClosure L) (varpi : K))
    (factor : HigherRadicalUnitFactorData base target varpi pi N beta) :
    let V := base.valuationSubring
    let e := ramificationIndex base target
    let alpha : AlgebraicClosure L := beta ^ (N / e)
    let Rₑ := AdjoinRoot (X ^ e - C varpi)
    let Cq := AdjoinRoot factor.q
    let F : IntermediateField K (AlgebraicClosure L) :=
      IntermediateField.adjoin K ({alpha} : Set (AlgebraicClosure L))
    let E : IntermediateField F (AlgebraicClosure L) :=
      targetCompositumOverLowerRadical (K := K) (L := L) e N beta
    let K' : IntermediateField F (AlgebraicClosure L) :=
      higherRadicalFieldOverLower (K := K) e N beta
    let M : IntermediateField F (AlgebraicClosure L) := E ⊔ K'
    let : IsFractionRing V K := base.valuationSubring_isFractionRing
    let : IsIntegrallyClosed V := base.valuationSubring_isIntegrallyClosed
    let : Algebra V F :=
      ((algebraMap K F).comp (algebraMap V K)).toAlgebra
    let : IsScalarTower V K F := IsScalarTower.of_algebraMap_eq' rfl
    let eRₑ : (K ⊗[V] Rₑ) ≃ₐ[K] F :=
      pureRadicalGenericFiberAlgEquiv he varpi hvarpiPrime alpha halphaPow
    let : Algebra Rₑ F :=
      (genericFiberRightAlgHom eRₑ).toRingHom.toAlgebra
    let : Algebra Rₑ Cq :=
      factor.radicalToUnitFactor.toRingHom.toAlgebra
    let : Algebra Rₑ K' :=
      ((algebraMap F K').comp (algebraMap Rₑ F)).toAlgebra
    let : IsScalarTower Rₑ F K' :=
      IsScalarTower.of_algebraMap_eq' rfl
    let I := lowerUnitFactorHigherGenericComponentIdeal
      base target varpi pi N beta he hvarpiPrime halphaPow factor
    (((lowerUnitFactorHigherGenericComponentAlgEquiv
        base target varpi pi N beta he hvarpiPrime halphaPow factor)
      (Ideal.Quotient.mk I
        (1 ⊗ₜ[Rₑ] AdjoinRoot.root factor.q)) : M) :
          AlgebraicClosure L) = factor.delta := by
  intro V e alpha Rₑ Cq F E K' M hFrac hClosed algVF towerVKF eRₑ
    algReF algReCq algReKprime towerReFKprime I
  let : Algebra K' M :=
    DiscreteValuationField.FieldCompositum.supRightAlgebra
      (K := F) (Ω := AlgebraicClosure L) E K'
  let : FiniteDimensional K L := finiteDimensional_targetField base target
  let : FiniteDimensional F E := finiteDimensional_lowerCompositum e N beta
  let eGeneric : (F ⊗[Rₑ] Cq) ≃ₐ[F] E :=
    lowerUnitFactorGenericFiberAlgEquiv
      base target varpi pi N beta he hvarpiPrime halphaPow factor
  exact (quotientComparison_tmul_right_coe E K' eGeneric (AdjoinRoot.root factor.q)).trans
    (lowerUnitFactorGenericFiberAlgEquiv_root_coe
      base target varpi pi N beta he hvarpiPrime halphaPow factor)

end EtaleFundamentalGroups.Kummer

end
