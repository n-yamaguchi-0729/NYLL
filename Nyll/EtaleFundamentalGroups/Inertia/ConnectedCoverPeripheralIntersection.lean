/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.ConnectedCoverActualInertia
public import Nyll.EtaleFundamentalGroups.Inertia.ConnectedCoverActualDecomposition
public import Mathlib.RingTheory.Ideal.Pointwise

/-! # The exact native inertia and decomposition on the same covering place -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory SchemeTheory
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory
open AlgebraicCurve IsDedekindDomain AnabelianGeometry.WeightFiltration
open scoped Pointwise

namespace EtaleFundamentalGroups.Inertia

attribute [local instance]
  Place.instIsFractionRingIntegralClosureAt
  Place.instIsDedekindDomainIntegralClosureAt
  Place.instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  Place.instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  placeBaseAmbientAlgebra placeBaseAmbientTower
  extendingPlaceAmbientAlgebra extendingPlaceAmbientTower
  Place.placeOfPrimeAlgebra Place.placeOfPrimeIsScalarTower
  Place.placeOfPrimeIsLocalization finiteNormalizationPlaceAmbientTower
  normalizationCommAlgGaloisAction

/-- The same original cover point and the same localized normalization prime realize
both exact peripheral intersections in the original fundamental groups. -/
theorem connectedCover_actualPlacePeripheral_images
    {U : Scheme} [IsIntegral U] [IsNormalIntegral U]
    [IsLocallyNoetherian U] [ConnectedSpace U]
    (Ω : Type) [Field Ω] [Algebra U.functionField Ω]
    [IsSepClosure U.functionField Ω] [IsSepClosed Ω]
    {k : Type} [Field k] [Algebra k U.functionField]
    (v : Place k U.functionField)
    (Q : Ideal (normalizationCommAlgCat v.toValuationSubring Ω)) [Q.IsPrime]
    (W : FiniteEtale U) [IsConnected W]
    (w : (fiber (U.genericExtensionMorphism Ω)).obj W) :
    let : IsIntegral W.left := isIntegral_left_of_isConnected_finiteEtale W
    let K := U.functionField
    let L := W.left.functionField
    let : Algebra K L := finiteEtaleFunctionFieldAlgebra W
    let : FiniteDimensional K L :=
      finiteDimensional_functionField_of_finiteEtale_isConnected W
    let : Algebra.IsSeparable K L :=
      isSeparable_functionField_of_finiteEtale_isConnected W
    let g := fiberObjEquivHom (U.genericExtensionMorphism Ω) W w
    let j := finiteEtaleGenericHomFunctionFieldAlgHom W g
    let : Algebra L Ω := j.toRingHom.toAlgebra
    let : IsScalarTower K L Ω := by
      apply IsScalarTower.of_algebraMap_eq'
      ext z
      exact (j.commutes z).symm
    let : IsSepClosure L Ω :=
      ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K L Ω⟩
    let jL := W.left.fromSpecStalk (genericPoint W.left)
    let hpoint : (ξ L Ω ≫ jL) ≫ W.hom = U.genericExtensionMorphism Ω :=
      finiteEtaleGenericHomFunctionFieldAlgHom_spec_comp W g
    let i := (pointedFundamentalGroupHom W.hom (ξ L Ω ≫ jL)
      (U.genericExtensionMorphism Ω) hpoint).toMonoidHom
    let qL := (fieldSourceAbsoluteGaloisHom L Ω jL).toMonoidHom
    let : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
    let : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq' rfl
    ∀ (P : HeightOneSpectrum (Place.integralClosureAt L v)),
      P.asIdeal = absoluteNormalizationPrimeContraction
        (A := v.toValuationSubring) (L := L) (Omega := Ω) Q →
      let R := (Place.placeOfPrime P).toValuationSubring
      let : MulAction Gal(Ω/L) (Ideal (integralClosure R Ω)) :=
        let : MulSemiringAction Gal(Ω/L) (integralClosure R Ω) :=
          inferInstance
        Ideal.pointwiseDistribMulAction.toMulAction
      let QB := Q.comap (normalizationIntegralBaseRingEquiv
        v.toValuationSubring (Place.integralClosureAt L v) Ω).toRingHom
      let q := QB.map
        (normalizationBaseLocalizationRingMap (Place.integralClosureAt L v) R Ω)
      q.IsMaximal ∧
        (genericPlaceInertia W.left (Place.placeOfPrime P) q).map i =
          genericPlaceInertia U v Q ⊓ i.range ∧
        ((MulAction.stabilizer Gal(Ω/L) q).map qL).map i =
          (MulAction.stabilizer Gal(Ω/K) Q).map
            (absoluteGenericGaloisToFundamentalGroup U Ω) ⊓ i.range := by
  intro integral K L baseAlgebra finiteExtension separableExtension g j ambientAlgebra
    ambientTower sepClosure jL hpoint i qL coefficientAlgebra coefficientTower P hP R
    idealAction QB q
  let Qraw : Ideal (integralClosure v.toValuationSubring Ω) := Q
  let : Qraw.IsPrime := ‹Q.IsPrime›
  have hI := connectedCover_actualPlaceInertia_image Ω v Qraw W w P hP
  have hD := connectedCover_actualPlaceDecomposition_image Ω v Q W w P hP
  exact ⟨hD.1, hI.2, hD.2⟩

end EtaleFundamentalGroups.Inertia
