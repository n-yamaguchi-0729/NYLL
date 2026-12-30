/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Kummer.Completions.ChosenFactor.ExactRootFractionDegree
public import Nyll.SchemeTheory.FiniteEtale.Away.AlgEquivTransport
public import Nyll.EtaleFundamentalGroups.Normalization.IntegralClosure.BoundaryAwayFieldEquiv
public import Nyll.EtaleFundamentalGroups.Kummer.Completions.ChosenFactor.ExponentUnit.Core
public import Nyll.EtaleFundamentalGroups.Kummer.Completions.RegularLocal.ExactRootRightComparison
public import Nyll.EtaleFundamentalGroups.Kummer.RootCovers.Local.RegularSystem
public import StacksFrontier.RingTheory.IntegrallyClosed.Stability

/-!
# The maximal-adic chosen-factor terminal for one selected root

Work over a complete two-dimensional regular local prefix `A`, with selected
parameter `y`.  The actual finite-etale local factor `D` of the one-root
cover becomes the literal root cover after the explicit finite residue lift
`C / A`.

If a prefix component over `Frac(C)` has the exact selected height-one
ramification index, the complete regular-local degree sandwich identifies it
with `Frac(D)`.  Mapping integral closures along this sourced field
equivalence identifies the prefix normalization with `D`; regular-system
geometry proves internally that the root factor is integrally closed.  The
prefix boundary Away property therefore transports to `D`.  Composing with
the finite-etale base `A -> C` gives the literal boundary Away map required by
the complete chosen-factor exponent terminal.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

open Polynomial
open scoped TensorProduct
open RingTheory.Sequence
open ValuationTheory.DiscreteValuationField
open ValuationTheory.DiscreteValuationField.ValuedExtension

universe u v w

/-- If `C / A` is etale and the localized map `C_y -> D_y` is etale, then
the literal localized composite `A_y -> D_y` is etale.

Unlike `localization_awayMap_etale_of_etale_extension`, the etale map here is
on the base side of the tower.  The proof identifies `C_y` with the scalar
extension of `C` to `A_y`, then composes the two localized maps. -/
theorem localization_awayMap_etale_of_etale_base_and_away_extension
    {A C D : Type*}
    [CommRing A] [CommRing C] [CommRing D]
    [Algebra A C] [Algebra C D] [Algebra.Etale A C]
    (f : A)
    (hAway :
      (Localization.awayMap (algebraMap C D) (algebraMap A C f)).Etale) :
    (Localization.awayMap
      ((algebraMap C D).comp (algebraMap A C)) f).Etale := by
  let fC : C := algebraMap A C f
  let fD : D := algebraMap C D fC
  let S := Localization.Away f
  let T := Localization.Away fC
  let U := Localization.Away fD
  let mapST : S →+* T :=
    Localization.awayMap (algebraMap A C) f
  let mapTU : T →+* U :=
    Localization.awayMap (algebraMap C D) fC
  let mapSU : S →+* U :=
    Localization.awayMap
      ((algebraMap C D).comp (algebraMap A C)) f
  let : Algebra S T := mapST.toAlgebra
  let : Algebra T U := mapTU.toAlgebra
  let : Algebra S U := mapSU.toAlgebra
  have hcomp : mapTU.comp mapST = mapSU := by
    apply IsLocalization.ringHom_ext (Submonoid.powers f)
    ext a
    simp only [RingHom.comp_apply]
    calc
      mapTU (mapST (algebraMap A S a)) =
          mapTU (algebraMap C T (algebraMap A C a)) := by
        rw [show mapST (algebraMap A S a) =
            algebraMap C T (algebraMap A C a) by
          change IsLocalization.map T (algebraMap A C) _
              (algebraMap A S a) = algebraMap C T (algebraMap A C a)
          exact IsLocalization.map_eq _ a]
      _ = algebraMap D U (algebraMap C D (algebraMap A C a)) := by
        change IsLocalization.map U (algebraMap C D) _
            (algebraMap C T (algebraMap A C a)) = _
        exact IsLocalization.map_eq _ (algebraMap A C a)
      _ = mapSU (algebraMap A S a) := by
        change algebraMap D U
            (((algebraMap C D).comp (algebraMap A C)) a) =
          IsLocalization.map U
            ((algebraMap C D).comp (algebraMap A C)) _
              (algebraMap A S a)
        exact (IsLocalization.map_eq _ a).symm
  let : IsScalarTower S T U :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      (DFunLike.congr_fun hcomp x).symm
  have hST : Algebra.Etale S T := by
    let : IsScalarTower A C T := IsScalarTower.of_algebraMap_eq' rfl
    let : IsScalarTower A S T := by
      apply IsScalarTower.of_algebraMap_eq
      intro a
      change algebraMap A T a = mapST (algebraMap A S a)
      rw [IsScalarTower.algebraMap_apply A C T]
      change algebraMap C T (algebraMap A C a) =
        IsLocalization.map T (algebraMap A C) _ (algebraMap A S a)
      exact (IsLocalization.map_eq _ a).symm
    let : Algebra.Etale A S := Algebra.Etale.of_isLocalizationAway f
    let : Algebra.Etale C T := Algebra.Etale.of_isLocalizationAway fC
    let : Algebra.Etale A T := Algebra.Etale.comp A C T
    exact Algebra.Etale.of_restrictScalars A S T
  let : Algebra.Etale S T := hST
  let : Algebra.Etale T U := by
    simpa only [mapTU, fC, fD, T, U] using hAway.toAlgebra
  exact (show Algebra.Etale S U from Algebra.Etale.comp S T U)

/-- The algebra on a chosen tensor factor restricts to the original base action. -/
theorem tensorChosenFactorRight_tower
    {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra A B] [Algebra A C] [Algebra B D] [Algebra A D] [IsScalarTower A B D]
    (e : (B ⊗[A] C) ≃ₐ[B] D) :
    letI : Algebra C D := tensorChosenFactorRightAlgebra e
    IsScalarTower A C D := by
  let : Algebra C D := tensorChosenFactorRightAlgebra e
  apply IsScalarTower.of_algebraMap_eq
  intro x
  exact (IsScalarTower.algebraMap_apply A B D x).trans <|
    (e.commutes (algebraMap A B x)).symm.trans <|
      congrArg e (DFunLike.congr_fun (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
        (R := A) (A := B) (B := C)) x)

private theorem oneRoot_away_of_bijective
    {A C D KC P Omega : Type u}
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing C] [IsLocalRing C] [Algebra A C] [Module.Finite A C] [Algebra.Etale A C]
    [CommRing D] [IsDomain D] [Algebra A D] [Algebra C D] [IsScalarTower A C D]
    [Field KC] [Field P] [Field Omega] [Algebra C KC] [Algebra C P]
    [Algebra D P] [IsFractionRing D P] [IsScalarTower C D P]
    [Algebra KC P] [IsScalarTower C KC P]
    [Algebra KC Omega] [Algebra C Omega] [IsScalarTower C KC Omega]
    [Algebra Omega P] [IsScalarTower KC Omega P]
    {y z : A} (hreg : IsRegular A [y, z])
    (hgen : Ideal.ofList [y, z] = IsLocalRing.maximalIdeal A)
    {N : ℕ} (hN : 0 < N)
    (eRoot : AdjoinRoot (Polynomial.X ^ N - Polynomial.C (algebraMap A C y)) ≃ₐ[C] D)
    (hbij : Function.Bijective (algebraMap Omega P))
    (hAway : (Localization.awayMap
      (algebraMap C (integralClosure C Omega)) (algebraMap A C y)).Etale) :
    (Localization.awayMap (algebraMap A D) y).Etale := by
  let yC := algebraMap A C y
  let Rn := AdjoinRoot (Polynomial.X ^ N - Polynomial.C yC)
  let : Module.Free A C := Module.free_of_flat_of_isLocalRing
  have geom := finiteEtale_regularSystem_geometry (C := C) hreg hgen
  let : IsNoetherianRing C := geom.1
  let : IsDomain Rn := eRoot.toMulEquiv.isDomain D
  let : IsRegularLocalRing Rn :=
    isRegularLocalRing_adjoinRoot_X_pow_sub_C_of_regular_parameters
      (a := yC) (rs := [algebraMap A C z]) hN geom.2.2.1 geom.2.2.2.1
  let : IsIntegrallyClosed Rn := _root_.isIntegrallyClosed_of_isRegularLocalRing Rn
  let : IsIntegrallyClosed D := IsIntegrallyClosed.of_equiv eRoot.toRingEquiv
  let : Module.Finite C Rn :=
    @AlgebraicGeometry.standardTamelyRamifiedAlgebra_finite _ _ yC _ ⟨hN.ne'⟩
  let : Module.Finite C D := Module.Finite.equiv eRoot.toLinearEquiv
  let : Algebra.IsIntegral C D := Algebra.IsIntegral.of_finite C D
  let : IsIntegralClosure D C P :=
    IsIntegralClosure.of_isIntegrallyClosed D C P
  let : IsScalarTower C Omega P := IsScalarTower.to₁₃₄ C KC Omega P
  have hAwayP := integralClosure_boundaryAway_of_bijective_fieldTower_algebraMap
    (A := C) (L := Omega) (P := P) hbij yC hAway
  let e := IsIntegralClosure.equiv C (integralClosure C P) P D
  rw [IsScalarTower.algebraMap_eq A C D]
  exact localization_awayMap_etale_of_etale_base_and_away_extension
    (C := C) (D := D) y (localization_awayMap_etale_of_algEquiv e yC hAwayP)

/-- Source terminal for a completed one-root chosen factor over a regular
parameter pair.

The returned tensor coordinate is the actual complete chosen-factor
coordinate.  In its dependent continuation, `Omega` is the literal
finite-residue-base-changed prefix component.  The selected-height-one DVR
comparison and its exact ramification equality are the concrete outputs of
etale tensor base change.  From them and the prefix normalization Away
property this theorem produces `N` as a unit in the original complete local
ring.

No field degree, right-coordinate bijectivity, normalization comparison, or
boundary Away statement for `D` is a public input. -/
theorem
    exists_completeRegularPairChosenFactor_oneRoot_exponent_isUnit_of_prefixNormalizationAway
    {A : Type u}
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (y z : A)
    (hreg : IsRegular A [y, z])
    (hgen : Ideal.ofList [y, z] = IsLocalRing.maximalIdeal A)
    (N : ℕ) (hN : 0 < N)
    (hCharZero : CharZero (A ⧸ Ideal.span ({y} : Set A))) :
    let n : Fin 1 → ℕ := fun _ ↦ N
    let a : Fin 1 → A := fun _ ↦ y
    let B := iteratedRadical A 1 n a
    let hymax : y ∈ IsLocalRing.maximalIdeal A := by
      rw [← hgen]
      exact Ideal.subset_span List.mem_cons_self
    letI : IsDomain A := isDomain_of_regularSystem [y, z] hreg hgen
    letI : IsLocalRing B := isLocalRing_iteratedRadical n a
      (fun _ ↦ hN) (fun _ ↦ hymax)
    ∀ {D : Type u} [CommRing D] [Algebra B D]
      [Algebra A D] [IsScalarTower A B D]
      [Module.Finite B D] [Algebra.Etale B D],
      ∀ (q : Ideal D) [q.IsPrime]
        [q.LiesOver (IsLocalRing.maximalIdeal B)],
        ∀ (hunique : ∀ Q : Ideal D, Q.IsPrime →
          Q.LiesOver (IsLocalRing.maximalIdeal B) → Q = q),
          letI : Module.Finite A B :=
            finite_iteratedRadical n a (fun _ ↦ hN)
          letI : Module.FaithfullyFlat A B :=
            faithfullyFlat_iteratedRadical n a (fun _ ↦ hN)
          letI : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
          letI : IsLocalHom (algebraMap A B) :=
            Algebra.IsIntegral.isLocalHom A B
          letI : IsAdicComplete (IsLocalRing.maximalIdeal B) B :=
            isAdicComplete_maximalIdeal_of_finite_local_of_fg (A := A) (B := B)
              (IsLocalRing.maximalIdeal A).fg_of_isNoetherianRing
          letI : IsLocalRing D :=
            isLocalRing_of_unique_prime_over_maximal q hunique
          letI : IsLocalHom (algebraMap B D) :=
            isLocalHom_of_unique_prime_over_maximal q hunique
          letI : Module.FaithfullyFlat B D :=
            faithfullyFlat_of_unique_prime_over_maximal q hunique
          letI : IsLocalHom (algebraMap A D) := by
            rw [IsScalarTower.algebraMap_eq A B D]
            infer_instance
          let k := IsLocalRing.ResidueField A
          let kB := IsLocalRing.ResidueField B
          let l := IsLocalRing.ResidueField D
          let eResidue : k ≃ₐ[k] kB :=
            AlgEquiv.ofBijective (Algebra.ofId k kB)
              (residueFieldMap_bijective_iteratedRadical n a
                (fun _ ↦ hN) (fun _ ↦ hymax))
          letI : Module.Finite k kB :=
            Module.Finite.equiv eResidue.toLinearEquiv
          letI : Module.Finite k l := Module.Finite.trans kB l
          letI : Algebra.IsSeparable k kB :=
            AlgEquiv.Algebra.isSeparable eResidue
          letI : Algebra.IsSeparable k l :=
            Algebra.IsSeparable.trans k kB l
          let C := Stacks.ArtinianGaloisLift.Lift A l
          letI : IsDomain C :=
            finiteEtaleResidueLiftIsDomain_of_regularSystem hreg hgen
          ∃ eTensor : (B ⊗[A] C) ≃ₐ[B] D,
            letI : Algebra C D := tensorChosenFactorRightAlgebra eTensor
            let yC := algebraMap A C y
            let Rn := AdjoinRoot (Polynomial.X ^ N - Polynomial.C yC)
            let eRoot : Rn ≃ₐ[C] D :=
              oneRootChosenFactorAlgEquiv N y eTensor
            letI : IsDomain Rn :=
              finiteEtaleResidueLift_adjoinRoot_isDomain_of_mem_regularSystem
                hreg hgen hN y List.mem_cons_self
            letI : IsDomain D := eRoot.symm.toMulEquiv.isDomain Rn
            letI : Module.Free C Rn :=
              @AlgebraicGeometry.standardTamelyRamifiedAlgebra_free _ _ yC _ ⟨hN.ne'⟩
            letI : FaithfulSMul C Rn := inferInstance
            let P := FractionRing D
            let KC := FractionRing C
            letI : Algebra C P :=
              fractionRingTargetBaseAlgebraOfAlgEquiv eRoot
            letI : @FaithfulSMul C P
                (fractionRingTargetBaseAlgebraOfAlgEquiv eRoot).toSMul :=
              fractionRingTargetBaseAlgebraOfAlgEquiv_faithfulSMul eRoot
            letI : @IsScalarTower C D P
                (inferInstance : Algebra C D).toSMul
                (inferInstance : Algebra D P).toSMul
                (fractionRingTargetBaseAlgebraOfAlgEquiv eRoot).toSMul :=
              fractionRingTargetBaseAlgebraOfAlgEquiv_isScalarTower eRoot
            letI : Algebra KC P := fractionRingAlgebraOfAlgEquiv eRoot
            letI : @IsScalarTower C KC P
                (inferInstance : Algebra C KC).toSMul
                (fractionRingAlgebraOfAlgEquiv eRoot).toSMul
                (fractionRingTargetBaseAlgebraOfAlgEquiv eRoot).toSMul :=
              fractionRingAlgebraOfAlgEquiv_isScalarTower eRoot
            ∀ {Omega : Type u} [Field Omega]
              [Algebra KC Omega] [Algebra Omega P]
              [IsScalarTower KC Omega P],
              ∀ (base : DVF.{u, v} KC) (target : DVF.{u, w} Omega)
                [base.valuation.HasExtension target.valuation]
                [Module.Finite base.valuationSubring
                  target.valuationSubring],
                ramificationIndex base target = N →
                  letI : Algebra C Omega :=
                    ((algebraMap KC Omega).comp (algebraMap C KC)).toAlgebra
                  letI : @IsScalarTower C KC Omega
                      (inferInstance : Algebra C KC).toSMul
                      (inferInstance : Algebra KC Omega).toSMul
                      (((algebraMap KC Omega).comp
                        (algebraMap C KC)).toAlgebra).toSMul :=
                    compositeAlgebra_toSMul_isScalarTower
                  letI : @IsScalarTower C Omega P
                      (((algebraMap KC Omega).comp
                        (algebraMap C KC)).toAlgebra).toSMul
                      (inferInstance : Algebra Omega P).toSMul
                      (fractionRingTargetBaseAlgebraOfAlgEquiv eRoot).toSMul :=
                    IsScalarTower.of_algebraMap_eq fun x ↦ by
                      change algebraMap C P x = algebraMap Omega P
                        (algebraMap KC Omega (algebraMap C KC x))
                      calc
                        algebraMap C P x =
                            algebraMap KC P (algebraMap C KC x) :=
                          IsScalarTower.algebraMap_apply C KC P x
                        _ = algebraMap Omega P
                            (algebraMap KC Omega (algebraMap C KC x)) :=
                          IsScalarTower.algebraMap_apply KC Omega P _
                  (Localization.awayMap
                    (algebraMap C (integralClosure C Omega)) yC).Etale →
                    IsUnit (N : A) := by
  intro n a B hymax D _ _ _ _ _ _ q _ _ hunique k kB l eResidue C
  let : IsDomain A := isDomain_of_regularSystem [y, z] hreg hgen
  have hn : ∀ i, 0 < n i := fun _ ↦ hN
  have ha : ∀ i, a i ∈ IsLocalRing.maximalIdeal A := fun _ ↦ hymax
  let : IsLocalRing B := isLocalRing_iteratedRadical n a hn ha
  let : Module.Finite A B := finite_iteratedRadical n a hn
  let : Module.FaithfullyFlat A B := faithfullyFlat_iteratedRadical n a hn
  let : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
  let : IsLocalHom (algebraMap A B) := Algebra.IsIntegral.isLocalHom A B
  let : IsLocalRing D := isLocalRing_of_unique_prime_over_maximal q hunique
  let : IsLocalHom (algebraMap B D) :=
    isLocalHom_of_unique_prime_over_maximal q hunique
  let : IsLocalHom (algebraMap A D) := by
    rw [IsScalarTower.algebraMap_eq A B D]
    infer_instance
  let : Module.Finite k kB :=
    Module.Finite.equiv eResidue.toLinearEquiv
  let : Module.Finite k l := Module.Finite.trans kB l
  let : Algebra.IsSeparable k kB := AlgEquiv.Algebra.isSeparable eResidue
  let : Algebra.IsSeparable k l := Algebra.IsSeparable.trans k kB l
  let : IsDomain C :=
    finiteEtaleResidueLiftIsDomain_of_regularSystem hreg hgen
  obtain ⟨eTensor, hCompare⟩ :=
    exists_completeRegularLocalChosenFactor_oneRoot_rightAlgebraMap_bijective_of_exactRamification
      hreg hgen N hN y List.mem_cons_self (D := D) q hunique
  refine ⟨eTensor, ?_⟩
  let : Algebra C D := tensorChosenFactorRightAlgebra eTensor
  let : IsScalarTower A C D := tensorChosenFactorRight_tower eTensor
  intro yC Rn eRoot P KC
  let : IsDomain Rn :=
    finiteEtaleResidueLift_adjoinRoot_isDomain_of_mem_regularSystem
      hreg hgen hN y List.mem_cons_self
  let : IsDomain D := eRoot.symm.toMulEquiv.isDomain Rn
  let : Module.Free C Rn :=
    @AlgebraicGeometry.standardTamelyRamifiedAlgebra_free _ _ yC _ ⟨hN.ne'⟩
  let : FaithfulSMul C Rn := inferInstance
  let : Algebra C P := fractionRingTargetBaseAlgebraOfAlgEquiv eRoot
  let : @IsScalarTower C D P
      (inferInstance : Algebra C D).toSMul
      (inferInstance : Algebra D P).toSMul
      (fractionRingTargetBaseAlgebraOfAlgEquiv eRoot).toSMul :=
    fractionRingTargetBaseAlgebraOfAlgEquiv_isScalarTower eRoot
  let : Algebra KC P := fractionRingAlgebraOfAlgEquiv eRoot
  let : @IsScalarTower C KC P
      (inferInstance : Algebra C KC).toSMul
      (fractionRingAlgebraOfAlgEquiv eRoot).toSMul
      (fractionRingTargetBaseAlgebraOfAlgEquiv eRoot).toSMul :=
    fractionRingAlgebraOfAlgEquiv_isScalarTower eRoot
  intro Omega _ _ _ _ base target _ _ hExact
  let : Algebra C Omega :=
    ((algebraMap KC Omega).comp (algebraMap C KC)).toAlgebra
  let : @IsScalarTower C KC Omega
      (inferInstance : Algebra C KC).toSMul
      (inferInstance : Algebra KC Omega).toSMul
      (((algebraMap KC Omega).comp
        (algebraMap C KC)).toAlgebra).toSMul :=
    compositeAlgebra_toSMul_isScalarTower
  intro hAwayOmega
  have hbij : Function.Bijective (algebraMap Omega P) :=
    hCompare base target hExact
  have hAwayProduct :
      (Localization.awayMap (algebraMap A D) (∏ i, a i)).Etale := by
    rw [Fin.prod_univ_one a]
    exact oneRoot_away_of_bijective (C := C) (D := D) (KC := KC)
      (P := P) (Omega := Omega) hreg hgen hN eRoot hbij hAwayOmega
  have hyPrime : Prime y := prime_of_mem_regularSystem hreg hgen List.mem_cons_self
  exact all_exponents_isUnit_of_completeChosenFactor
    (IsLocalRing.maximalIdeal A).fg_of_isNoetherianRing
    n a hn ha (fun _ ↦ hyPrime) (fun _ ↦ hCharZero) (D := D) q hunique hAwayProduct (0 : Fin 1)

private theorem
    completeRegularPairChosenFactor_oneRoot_exponent_isUnit_of_exactNormalizationPrime
    {A : Type u}
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (y z : A)
    (hreg : IsRegular A [y, z])
    (hgen : Ideal.ofList [y, z] = IsLocalRing.maximalIdeal A)
    (N : ℕ) (hN : 0 < N)
    (hCharZero : CharZero (A ⧸ Ideal.span ({y} : Set A))) :
    let n : Fin 1 → ℕ := fun _ ↦ N
    let a : Fin 1 → A := fun _ ↦ y
    let B := iteratedRadical A 1 n a
    let hymax : y ∈ IsLocalRing.maximalIdeal A := by
      rw [← hgen]
      exact Ideal.subset_span (by exact List.mem_cons_self)
    let : IsDomain A := isDomain_of_regularSystem [y, z] hreg hgen
    let : IsLocalRing B := isLocalRing_iteratedRadical n a
      (fun _ ↦ hN) (fun _ ↦ hymax)
    ∀ {D : Type u} [CommRing D] [Algebra B D]
      [Algebra A D] [IsScalarTower A B D]
      [Module.Finite B D] [Algebra.Etale B D],
      ∀ (q : Ideal D) [q.IsPrime]
        [q.LiesOver (IsLocalRing.maximalIdeal B)],
        ∀ (hunique : ∀ Q : Ideal D, Q.IsPrime →
          Q.LiesOver (IsLocalRing.maximalIdeal B) → Q = q),
          let : Module.Finite A B :=
            finite_iteratedRadical n a (fun _ ↦ hN)
          let : Module.FaithfullyFlat A B :=
            faithfullyFlat_iteratedRadical n a (fun _ ↦ hN)
          let : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
          let : IsLocalHom (algebraMap A B) :=
            Algebra.IsIntegral.isLocalHom A B
          let : IsAdicComplete (IsLocalRing.maximalIdeal B) B :=
            isAdicComplete_maximalIdeal_of_finite_local_of_fg (A := A) (B := B)
              (IsLocalRing.maximalIdeal A).fg_of_isNoetherianRing
          let : IsLocalRing D :=
            isLocalRing_of_unique_prime_over_maximal q hunique
          let : IsLocalHom (algebraMap B D) :=
            isLocalHom_of_unique_prime_over_maximal q hunique
          let : Module.FaithfullyFlat B D :=
            faithfullyFlat_of_unique_prime_over_maximal q hunique
          let : IsLocalHom (algebraMap A D) := by
            rw [IsScalarTower.algebraMap_eq A B D]
            infer_instance
          let k := IsLocalRing.ResidueField A
          let kB := IsLocalRing.ResidueField B
          let l := IsLocalRing.ResidueField D
          let eResidue : k ≃ₐ[k] kB :=
            AlgEquiv.ofBijective (Algebra.ofId k kB)
              (residueFieldMap_bijective_iteratedRadical n a
                (fun _ ↦ hN) (fun _ ↦ hymax))
          let : Module.Finite k kB :=
            Module.Finite.equiv eResidue.toLinearEquiv
          let : Module.Finite k l := Module.Finite.trans kB l
          let : Algebra.IsSeparable k kB :=
            AlgEquiv.Algebra.isSeparable eResidue
          let : Algebra.IsSeparable k l :=
            Algebra.IsSeparable.trans k kB l
          let C := Stacks.ArtinianGaloisLift.Lift A l
          let : IsDomain C :=
            finiteEtaleResidueLiftIsDomain_of_regularSystem hreg hgen
          ∃ eTensor : (B ⊗[A] C) ≃ₐ[B] D,
            let : Algebra C D := tensorChosenFactorRightAlgebra eTensor
            let yC := algebraMap A C y
            let Rn := AdjoinRoot (Polynomial.X ^ N - Polynomial.C yC)
            let eRoot : Rn ≃ₐ[C] D :=
              oneRootChosenFactorAlgEquiv N y eTensor
            let : IsDomain Rn :=
              finiteEtaleResidueLift_adjoinRoot_isDomain_of_mem_regularSystem
                hreg hgen hN y List.mem_cons_self
            let : IsDomain D := eRoot.symm.toMulEquiv.isDomain Rn
            let : Module.Free C Rn :=
              @AlgebraicGeometry.standardTamelyRamifiedAlgebra_free _ _ yC _ ⟨hN.ne'⟩
            let : FaithfulSMul C Rn := inferInstance
            let P := FractionRing D
            let KC := FractionRing C
            let : Algebra C P :=
              fractionRingTargetBaseAlgebraOfAlgEquiv eRoot
            let : @FaithfulSMul C P
                (fractionRingTargetBaseAlgebraOfAlgEquiv eRoot).toSMul :=
              fractionRingTargetBaseAlgebraOfAlgEquiv_faithfulSMul eRoot
            let : @IsScalarTower C D P
                (inferInstance : Algebra C D).toSMul
                (inferInstance : Algebra D P).toSMul
                (fractionRingTargetBaseAlgebraOfAlgEquiv eRoot).toSMul :=
              fractionRingTargetBaseAlgebraOfAlgEquiv_isScalarTower eRoot
            let : Algebra KC P := fractionRingAlgebraOfAlgEquiv eRoot
            let : @IsScalarTower C KC P
                (inferInstance : Algebra C KC).toSMul
                (fractionRingAlgebraOfAlgEquiv eRoot).toSMul
                (fractionRingTargetBaseAlgebraOfAlgEquiv eRoot).toSMul :=
              fractionRingAlgebraOfAlgEquiv_isScalarTower eRoot
            ∀ {K₀ L₀ : Type u} [Field K₀] [Field L₀]
              [Algebra K₀ KC] [Algebra K₀ L₀]
              [FiniteDimensional K₀ L₀] [IsGalois K₀ L₀],
              ∀ (m : Ideal (KC ⊗[K₀] L₀)) (hm : m.IsMaximal),
                let : m.IsMaximal := hm
                let Omega := GenericTensorFieldComponent m
                let : Algebra C Omega :=
                  ((algebraMap KC Omega).comp (algebraMap C KC)).toAlgebra
                let : @IsScalarTower C KC Omega
                    (inferInstance : Algebra C KC).toSMul
                    (inferInstance : Algebra KC Omega).toSMul
                    (((algebraMap KC Omega).comp
                      (algebraMap C KC)).toAlgebra).toSMul :=
                  compositeAlgebra_toSMul_isScalarTower
                ∀ [Algebra Omega P] [IsScalarTower KC Omega P],
                  let pC := Ideal.span ({yC} : Set C)
                  ∀ (Q : Ideal (integralClosure C Omega)) [Q.IsPrime]
                    [Q.LiesOver pC],
                    Q.ramificationIdx C = N →
                      (Localization.awayMap
                        (algebraMap C (integralClosure C Omega)) yC).Etale →
                        IsUnit (N : A) := by
  intro n a B hymax domainA localB D _ _ _ _ _ _ q _ _ hunique
    finiteAB ffAB integralAB localHomAB completeB localD localHomBD ffBD localHomAD
    k kB l eResidue finitekkB finitekl separablekkB separablekl C domainC
  have hn : ∀ i, 0 < n i := fun _ ↦ hN
  have ha : ∀ i, a i ∈ IsLocalRing.maximalIdeal A := fun _ ↦ hymax
  obtain ⟨eTensor, hCompare⟩ :=
    (
exists_completeRegularLocalChosenFactor_oneRoot_rightAlgebraMap_bijective_of_exactNormalizationPrime
      y z hreg hgen N hN hCharZero (D := D) q hunique)
  refine ⟨eTensor, ?_⟩
  intro algCD
  let : IsScalarTower A C D := tensorChosenFactorRight_tower eTensor
  intro yC Rn eRoot domainRn domainD freeCRn faithfulCRn P KC
    algCP faithfulCP towerCDP algKCP towerCKCP K₀ L₀ _ _ _ _ _ _
    m hm hmCached Omega algCOmega towerCKCOmega _ _ pC Q _ _ hExact hAwayOmega
  have hbij : Function.Bijective (algebraMap Omega P) :=
    hCompare (K₀ := K₀) (L₀ := L₀) m hm Q hExact
  have hAwayProduct :
      (Localization.awayMap (algebraMap A D) (∏ i, a i)).Etale := by
    rw [Fin.prod_univ_one a]
    exact oneRoot_away_of_bijective (C := C) (D := D) (KC := KC)
      (P := P) (Omega := Omega) hreg hgen hN eRoot hbij hAwayOmega
  have hyPrime : Prime y := prime_of_mem_regularSystem hreg hgen List.mem_cons_self
  exact all_exponents_isUnit_of_completeChosenFactor
    (IsLocalRing.maximalIdeal A).fg_of_isNoetherianRing
    n a hn ha (fun _ ↦ hyPrime) (fun _ ↦ hCharZero) (D := D) q hunique hAwayProduct (0 : Fin 1)

/-- Source terminal whose exact selected-height-one input is a prime of the
normalization of a literal Galois tensor component.

Compared with
`exists_completeRegularPairChosenFactor_oneRoot_exponent_isUnit_of_prefixNormalizationAway`,
this version exposes no valued field and no finite valuation-subring
extension.  The Galois component makes its ramification index divide its
field degree, and the complete chosen-factor coordinate supplies the
opposite degree bound. -/
theorem
    exists_completeRegularPairChosenFactor_oneRoot_exponent_isUnit_of_exactNormalizationPrime
    {A : Type u}
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (y z : A)
    (hreg : IsRegular A [y, z])
    (hgen : Ideal.ofList [y, z] = IsLocalRing.maximalIdeal A)
    (N : ℕ) (hN : 0 < N)
    (hCharZero : CharZero (A ⧸ Ideal.span ({y} : Set A))) :
    let n : Fin 1 → ℕ := fun _ ↦ N
    let a : Fin 1 → A := fun _ ↦ y
    let B := iteratedRadical A 1 n a
    let hymax : y ∈ IsLocalRing.maximalIdeal A := by
      rw [← hgen]
      exact Ideal.subset_span List.mem_cons_self
    letI : IsDomain A := isDomain_of_regularSystem [y, z] hreg hgen
    letI : IsLocalRing B := isLocalRing_iteratedRadical n a
      (fun _ ↦ hN) (fun _ ↦ hymax)
    ∀ {D : Type u} [CommRing D] [Algebra B D]
      [Algebra A D] [IsScalarTower A B D]
      [Module.Finite B D] [Algebra.Etale B D],
      ∀ (q : Ideal D) [q.IsPrime]
        [q.LiesOver (IsLocalRing.maximalIdeal B)],
        ∀ (hunique : ∀ Q : Ideal D, Q.IsPrime →
          Q.LiesOver (IsLocalRing.maximalIdeal B) → Q = q),
          letI : Module.Finite A B :=
            finite_iteratedRadical n a (fun _ ↦ hN)
          letI : Module.FaithfullyFlat A B :=
            faithfullyFlat_iteratedRadical n a (fun _ ↦ hN)
          letI : Algebra.IsIntegral A B := Algebra.IsIntegral.of_finite A B
          letI : IsLocalHom (algebraMap A B) :=
            Algebra.IsIntegral.isLocalHom A B
          letI : IsAdicComplete (IsLocalRing.maximalIdeal B) B :=
            isAdicComplete_maximalIdeal_of_finite_local_of_fg (A := A) (B := B)
              (IsLocalRing.maximalIdeal A).fg_of_isNoetherianRing
          letI : IsLocalRing D :=
            isLocalRing_of_unique_prime_over_maximal q hunique
          letI : IsLocalHom (algebraMap B D) :=
            isLocalHom_of_unique_prime_over_maximal q hunique
          letI : Module.FaithfullyFlat B D :=
            faithfullyFlat_of_unique_prime_over_maximal q hunique
          letI : IsLocalHom (algebraMap A D) := by
            rw [IsScalarTower.algebraMap_eq A B D]
            infer_instance
          let k := IsLocalRing.ResidueField A
          let kB := IsLocalRing.ResidueField B
          let l := IsLocalRing.ResidueField D
          let eResidue : k ≃ₐ[k] kB :=
            AlgEquiv.ofBijective (Algebra.ofId k kB)
              (residueFieldMap_bijective_iteratedRadical n a
                (fun _ ↦ hN) (fun _ ↦ hymax))
          letI : Module.Finite k kB :=
            Module.Finite.equiv eResidue.toLinearEquiv
          letI : Module.Finite k l := Module.Finite.trans kB l
          letI : Algebra.IsSeparable k kB :=
            AlgEquiv.Algebra.isSeparable eResidue
          letI : Algebra.IsSeparable k l :=
            Algebra.IsSeparable.trans k kB l
          let C := Stacks.ArtinianGaloisLift.Lift A l
          letI : IsDomain C :=
            finiteEtaleResidueLiftIsDomain_of_regularSystem hreg hgen
          ∃ eTensor : (B ⊗[A] C) ≃ₐ[B] D,
            letI : Algebra C D := tensorChosenFactorRightAlgebra eTensor
            let yC := algebraMap A C y
            let Rn := AdjoinRoot (Polynomial.X ^ N - Polynomial.C yC)
            let eRoot : Rn ≃ₐ[C] D :=
              oneRootChosenFactorAlgEquiv N y eTensor
            letI : IsDomain Rn :=
              finiteEtaleResidueLift_adjoinRoot_isDomain_of_mem_regularSystem
                hreg hgen hN y List.mem_cons_self
            letI : IsDomain D := eRoot.symm.toMulEquiv.isDomain Rn
            letI : Module.Free C Rn :=
              @AlgebraicGeometry.standardTamelyRamifiedAlgebra_free _ _ yC _ ⟨hN.ne'⟩
            letI : FaithfulSMul C Rn := inferInstance
            let P := FractionRing D
            let KC := FractionRing C
            letI : Algebra C P :=
              fractionRingTargetBaseAlgebraOfAlgEquiv eRoot
            letI : @FaithfulSMul C P
                (fractionRingTargetBaseAlgebraOfAlgEquiv eRoot).toSMul :=
              fractionRingTargetBaseAlgebraOfAlgEquiv_faithfulSMul eRoot
            letI : @IsScalarTower C D P
                (inferInstance : Algebra C D).toSMul
                (inferInstance : Algebra D P).toSMul
                (fractionRingTargetBaseAlgebraOfAlgEquiv eRoot).toSMul :=
              fractionRingTargetBaseAlgebraOfAlgEquiv_isScalarTower eRoot
            letI : Algebra KC P := fractionRingAlgebraOfAlgEquiv eRoot
            letI : @IsScalarTower C KC P
                (inferInstance : Algebra C KC).toSMul
                (fractionRingAlgebraOfAlgEquiv eRoot).toSMul
                (fractionRingTargetBaseAlgebraOfAlgEquiv eRoot).toSMul :=
              fractionRingAlgebraOfAlgEquiv_isScalarTower eRoot
            ∀ {K₀ L₀ : Type u} [Field K₀] [Field L₀]
              [Algebra K₀ KC] [Algebra K₀ L₀]
              [FiniteDimensional K₀ L₀] [IsGalois K₀ L₀],
              ∀ (m : Ideal (KC ⊗[K₀] L₀)) (hm : m.IsMaximal),
                letI : m.IsMaximal := hm
                let Omega := GenericTensorFieldComponent m
                letI : Algebra C Omega :=
                  ((algebraMap KC Omega).comp (algebraMap C KC)).toAlgebra
                letI : @IsScalarTower C KC Omega
                    (inferInstance : Algebra C KC).toSMul
                    (inferInstance : Algebra KC Omega).toSMul
                    (((algebraMap KC Omega).comp
                      (algebraMap C KC)).toAlgebra).toSMul :=
                  compositeAlgebra_toSMul_isScalarTower
                ∀ [Algebra Omega P] [IsScalarTower KC Omega P],
                  let pC := Ideal.span ({yC} : Set C)
                  ∀ (Q : Ideal (integralClosure C Omega)) [Q.IsPrime]
                    [Q.LiesOver pC],
                    Q.ramificationIdx C = N →
                      (Localization.awayMap
                        (algebraMap C (integralClosure C Omega)) yC).Etale →
                        IsUnit (N : A) := by
  exact completeRegularPairChosenFactor_oneRoot_exponent_isUnit_of_exactNormalizationPrime
    y z hreg hgen N hN hCharZero

end EtaleFundamentalGroups.Kummer

end
