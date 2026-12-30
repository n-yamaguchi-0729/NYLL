module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.GenericTensor.FieldComponent.OfFieldTower
public import Nyll.EtaleFundamentalGroups.Kummer.Normalization.ChosenPrime.Final.BoundaryAwayLocal
public import Nyll.EtaleFundamentalGroups.Kummer.GenericTensor.FieldComponent.BaseEquivRightBijective

/-!
# Primitive boundary Away on the full-field multiplication component

The Tag prime first selects an actual generic component over its pointed
local base.  The pointed fraction-field comparison turns that component into
a literal component of `K ⊗[K] L`; its right coordinate is therefore an
isomorphism, produced without a comparison hypothesis.  We use that
isomorphism to transport the selected normalization prime to `L`.

If the full root field already acts on `L`, multiplication selects a
canonical component of `F' ⊗[K] L`.  Pulling the transported prime back to
this component gives a direct comparison of its local ring with the
chosen étale factor. Étaleness away from the boundary transfers along
this comparison.

No component equality, normalization comparison, or bijectivity statement is
an input to the theorem below.
-/

public section

noncomputable section

open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

universe uR uC uF uF' uL

private theorem exists_basePrime_localEquiv
    {B K L : Type*} [CommRing B] [Field K] [Field L]
    [Algebra B K] [Algebra K L] [Algebra B L] [IsScalarTower B K L]
    (n : MaximalSpectrum (K ⊗[K] L)) :
    let M := GenericTensorFieldComponent n.asIdeal
    let : Algebra B M := genericTensorFieldComponentLeftScalarAlgebra (R := B) n.asIdeal
    ∀ p : PrimeSpectrum (integralClosure B M),
      ∃ q : PrimeSpectrum (integralClosure B L),
        Nonempty (Localization.AtPrime p.asIdeal ≃ₐ[B] Localization.AtPrime q.asIdeal) := by
  intro M alg p
  let : Algebra L M := genericTensorFieldComponentRightAlgebra n.asIdeal
  let : IsScalarTower B K M := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : IsScalarTower K L M := genericTensorFieldComponent_right_isScalarTower n.asIdeal
  let : IsScalarTower B L M := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    rw [IsScalarTower.algebraMap_apply B K M, IsScalarTower.algebraMap_apply B K L,
      IsScalarTower.algebraMap_apply K L M]
  have hright : Function.Bijective (algebraMap L M) :=
    genericTensorFieldComponentRight_bijective_of_base_bijective
      (K₀ := K) (K₁ := K) (L := L) Function.bijective_id n.asIdeal
  let E := (AlgEquiv.ofBijective (IsScalarTower.toAlgHom B L M) hright).mapIntegralClosure
  let q : Ideal (integralClosure B L) := p.asIdeal.comap E.toRingHom
  exact ⟨⟨q, inferInstance⟩, ⟨(Localization.localAlgEquiv q p.asIdeal E rfl).symm⟩⟩

/-- The canonical full-field multiplication component contains a
normalization prime at which the primitive Tag boundary Away map is etale.

The only extra field datum is the honest action of `F'` on `L`.  In the
full-root application this action is produced from all target roots before
this theorem is invoked.  The intermediate field `F` is retained so that the
output prime can be transported to the literal second-stage component of the
same tower. -/
theorem
    exists_etaleChosenLocalFactor_fullFieldFinalComponent_boundaryAway_local
    {R : Type uR} {C : Type uC}
    {F : Type uF} {F' : Type uF'} {L : Type uL}
    [CommRing R] [IsDomain R] [HenselianLocalRing R]
    [CommRing C] [IsNoetherianRing C]
    [Algebra R C] [Algebra.Etale R C]
    [Field F] [Field F'] [Field L]
    [Algebra R L]
    [Algebra (FractionRing R) L]
    [IsScalarTower R (FractionRing R) L]
    [Algebra (FractionRing R) F]
    [Algebra F F'] [Algebra (FractionRing R) F']
    [IsScalarTower (FractionRing R) F F']
    [FiniteDimensional F F']
    [Algebra F' L]
    [IsScalarTower (FractionRing R) F' L]
    (f : R)
    (hAway :
      (Localization.awayMap
        (algebraMap R (integralClosure R L)) f).Etale)
    (P : Ideal C) [P.IsPrime]
    [P.LiesOver (IsLocalRing.maximalIdeal R)]
    (hres : Function.Bijective
      (Ideal.ResidueField.mapₐ (IsLocalRing.maximalIdeal R) P
        (Algebra.ofId R C)
        (P.over_def (IsLocalRing.maximalIdeal R))))
    (e : C ⊗[R] integralClosure R L)
    (P' : Ideal (C ⊗[R] integralClosure R L))
    [P'.IsPrime] [P'.LiesOver P]
    (heP' : e ∉ P')
    (hfinite : Module.Finite C (Localization.Away e))
    (hunique : ∀ P'' : Ideal (C ⊗[R] integralClosure R L),
      P''.IsPrime → P''.LiesOver P → e ∉ P'' → P'' = P') :
    let Cₚ := Localization.AtPrime P
    let K := FractionRing R
    let pointed : R ≃ₐ[R] Cₚ :=
      henselianPointedEtaleLocalizationAlgEquiv P hres
    let : IsDomain Cₚ := pointed.symm.toMulEquiv.isDomain R
    let : Algebra Cₚ K :=
      pointedBaseReverseFractionRingAlgebra pointed
    let cFullAlgebra : Algebra Cₚ F' :=
      ((algebraMap K F').comp (algebraMap Cₚ K)).toAlgebra
    let : Algebra Cₚ F' := cFullAlgebra
    let cTargetAlgebra : Algebra Cₚ L :=
      ((algebraMap K L).comp (algebraMap Cₚ K)).toAlgebra
    let : Algebra Cₚ L := cTargetAlgebra
    let m := fieldTowerTensorComponentIdeal
      (K := K) (K' := F') (L := L)
    let : m.IsMaximal :=
      fieldTowerTensorComponentIdeal_isMaximal
        (K := K) (K' := F') (L := L)
    let M := GenericTensorFieldComponent m
    let : Algebra Cₚ M :=
      genericTensorFieldComponentLeftScalarAlgebra (R := Cₚ) m
    ∃ (p : PrimeSpectrum (integralClosure Cₚ M)),
      let Dfinal := Localization.AtPrime p.asIdeal
      letI : CommRing Dfinal := OreLocalization.instCommRing
      letI : Algebra Cₚ Dfinal := inferInstance
      let fCₚ : Cₚ := algebraMap R Cₚ f
      @Algebra.Etale
        (Localization.Away fCₚ)
        (Localization.Away (algebraMap Cₚ Dfinal fCₚ))
        (OreLocalization.instCommRing (R := Cₚ))
        (OreLocalization.instCommRing (R := Dfinal))
        (Localization.awayMap (algebraMap Cₚ Dfinal) fCₚ).toAlgebra := by
  intro Cₚ K pointed sharedOwner1 cKAlgebra cFullAlgebra sharedOwner2 cTargetAlgebra sharedOwner3 m
    sharedOwner5 M sharedOwner7
  let Q := etaleChosenAwayPrime e P'
  let : Q.IsPrime := etaleChosenAwayPrime_isPrime e P' heP'
  let : Q.LiesOver P' :=
    etaleChosenAwayPrime_liesOver e P' heP'
  let : Q.LiesOver P := Ideal.LiesOver.trans Q P' P
  let Dₚ := Localization.AtPrime Q
  let algD : Algebra Cₚ Dₚ := Localization.AtPrime.algebraOfLiesOver P Q
  let : SMul Cₚ Dₚ := algD.toSMul
  let : Algebra Cₚ K := cKAlgebra
  let : SMul Cₚ K := cKAlgebra.toSMul
  let : SMul Cₚ F' := cFullAlgebra.toSMul
  let : SMul Cₚ L := cTargetAlgebra.toSMul
  let : IsScalarTower Cₚ K F' :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower Cₚ K L :=
    IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower Cₚ F' L := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    change algebraMap K L (algebraMap Cₚ K c) =
      algebraMap F' L (algebraMap K F' (algebraMap Cₚ K c))
    exact IsScalarTower.algebraMap_apply K F' L _
  let : Module.Finite R Cₚ :=
    Module.Finite.equiv pointed.toLinearEquiv
  let : FaithfulSMul R Cₚ :=
    (faithfulSMul_iff_algebraMap_injective R Cₚ).mpr <| by
      intro x y hxy
      apply pointed.injective
      simpa only [Algebra.algebraMap_self_apply] using
        (pointed.commutes x).trans (hxy.trans (pointed.commutes y).symm)
  obtain ⟨mTag, qTag, ⟨ETagComponent⟩⟩ :=
    exists_etaleChosenLocalFactor_finiteGenericFiberComponent_algEquiv
      (R := R) (C := C) (L := L) P e P' heP'
  obtain ⟨nBase, pBase, ⟨Epointed⟩⟩ :=
    exists_pointedRootRefinedComponent_localizationAlgEquiv
      (R := R) (C := Cₚ) (L := L)
      pointed mTag.asIdeal qTag.asIdeal
  obtain ⟨p, ⟨EbaseLocal⟩⟩ := exists_basePrime_localEquiv (B := Cₚ) nBase pBase
  let pTarget := p.asIdeal
  let : pTarget.IsPrime := p.isPrime
  let : m.IsMaximal :=
    sharedOwner5
  let : Algebra Cₚ M :=
    sharedOwner7
  let pFinal := fieldTowerTensorComponentIntegralClosurePrime
    (B := Cₚ) (K := K) (K' := F') (L := L) pTarget
  let : pFinal.IsPrime :=
    fieldTowerTensorComponentIntegralClosurePrime_isPrime
      (B := Cₚ) (K := K) (K' := F') (L := L) pTarget
  let Efield : Localization.AtPrime pFinal ≃ₐ[Cₚ]
      Localization.AtPrime pTarget :=
    fieldTowerTensorComponentIntegralClosureLocalizationAlgEquiv
      (B := Cₚ) (K := K) (K' := F') (L := L) pTarget
  let Etotal := ((ETagComponent.trans Epointed).trans EbaseLocal).trans Efield.symm
  refine ⟨⟨pFinal, inferInstance⟩, ?_⟩
  intro _ fCₚ
  have hTag :
      @Algebra.Etale
        (Localization.Away fCₚ)
        (Localization.Away (algebraMap Cₚ Dₚ fCₚ))
        _ _
        (Localization.awayMap (algebraMap Cₚ Dₚ) fCₚ).toAlgebra :=
    etaleChosenLocalFactor_pointed_boundaryAway
      (R := R) (C := C) (S := integralClosure R L)
      f hAway P e P' heP' hfinite hunique
  exact localization_awayMap_etale_of_algEquiv Etotal fCₚ hTag

end EtaleFundamentalGroups.Kummer

end
