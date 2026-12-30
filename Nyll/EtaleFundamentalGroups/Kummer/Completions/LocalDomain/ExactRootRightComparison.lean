module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Completions.Ramification.PrimeElementDivisibility
public import Nyll.EtaleFundamentalGroups.FiniteEtale.HenselianAscent
public import Nyll.EtaleFundamentalGroups.GenericTensor.FieldComponent.Basic
public import Nyll.EtaleFundamentalGroups.Kummer.Completions.ChosenFactor.ExactRootFractionDegree
public import Nyll.EtaleFundamentalGroups.Kummer.Completions.ChosenFactor.RightDomain

/-!
# Exact right comparison without a Noetherian complete base

The maximal-adic completion used in the selected-branch construction does
not currently carry a global `IsNoetherianRing` instance.  The exact-degree
sandwich only needs substantially less:

* the completed base is a complete local domain and its maximal ideal is
  finitely generated;
* the selected parameter is prime;
* the actual chosen factor is a domain.

The last item is concrete output of the retained normal chosen factor.  Its
tensor coordinate embeds the explicit finite-etale residue lift into that
factor, producing the lift's domain structure.  Finite-etale ascent produces
maximal-adic completeness of the lift.  Finally an exact normalization prime
over the mapped selected parameter produces its primality, and hence the DVR
needed for the Galois ramification divisibility theorem.
-/

public section

noncomputable section

namespace EtaleFundamentalGroups.Kummer

open Polynomial
open scoped TensorProduct

universe u

/-- Exact-normalization-prime degree sandwich for a complete local domain.

All comparison data are constructed in the theorem:

* the finite residue lift and the chosen tensor coordinate;
* domainhood and maximal-adic completeness of the residue lift;
* the exact root-field degree;
* the DVR at the literal normalization prime's contraction.

Thus neither Noetherianity/regularity of the completed base nor right-map
bijectivity or a field-degree comparison is a public input. -/
theorem
 exists_completeLocalDomainChosenFactor_oneRoot_rightAlgebraMap_bijective_of_exactNormalizationPrime
    {A : Type u}
    [CommRing A] [IsDomain A] [IsLocalRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (hmax : (IsLocalRing.maximalIdeal A).FG)
    (N : ℕ) (hN : 0 < N) (y : A) (hy : Prime y)
    (hCharZero : CharZero (A ⧸ Ideal.span ({y} : Set A))) :
    let n : Fin 1 → ℕ := fun _ ↦ N
    let a : Fin 1 → A := fun _ ↦ y
    let B := iteratedRadical A 1 n a
    let hymax : y ∈ IsLocalRing.maximalIdeal A :=
      (IsLocalRing.mem_maximalIdeal y).mpr
        (mem_nonunits_iff.mpr hy.not_isUnit)
    let : IsLocalRing B := isLocalRing_iteratedRadical n a
      (fun _ ↦ hN) (fun _ ↦ hymax)
    ∀ {D : Type u} [CommRing D] [IsDomain D] [Algebra B D]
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
            isAdicComplete_maximalIdeal_of_finite_local_of_fg (A := A) (B := B) hmax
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
          let : Algebra.Etale A C := inferInstance
          ∃ eTensor : (B ⊗[A] C) ≃ₐ[B] D,
            let : Algebra C D := tensorChosenFactorRightAlgebra eTensor
            let : IsDomain C := tensorChosenFactorRight_isDomain eTensor
            let yC := algebraMap A C y
            let Rn := AdjoinRoot (Polynomial.X ^ N - Polynomial.C yC)
            let eRoot : Rn ≃ₐ[C] D :=
              oneRootChosenFactorAlgEquiv N y eTensor
            let : IsDomain Rn := eRoot.toMulEquiv.isDomain D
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
                      Function.Bijective (algebraMap Omega P) := by
  intro n a B hymax localB D hCommD hDomainD algBD algAD towerABD finiteBD etaleBD
    q hqPrime hqOver hunique finiteAB flatAB integralAB localAB completeB
    localD localBD flatBD localAD k kB l eResidue finitekkB finitekl
    separablekkB separablekl C etaleAC
  have hn : ∀ i, 0 < n i := fun _ ↦ hN
  have ha : ∀ i, a i ∈ IsLocalRing.maximalIdeal A := fun _ ↦ hymax
  let : Algebra.IsIntegral A C := Algebra.IsIntegral.of_finite A C
  let : IsLocalHom (algebraMap A C) :=
    Algebra.IsIntegral.isLocalHom A C
  let : Module.FaithfullyFlat A C :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  let : IsAdicComplete (IsLocalRing.maximalIdeal C) C :=
    isAdicComplete_maximalIdeal_of_finiteEtale_of_isLocalHom
      (R := A) (S := C)
  let eTensor := Classical.choose
    (exists_iteratedRadicalChosenFactorAlgEquiv_of_fg
      hmax n a hn ha (D := D) q hunique)
  refine ⟨eTensor, ?_⟩
  intro algCD domainC yC Rn eRoot domainRn freeRn faithfulRn P KC
    algCP faithfulCP towerCDP algKCP towerCKCP
  have hP : Module.finrank KC P = N := by
    rw [IsFractionRing.finrank_eq C KC D P, ← eRoot.toLinearEquiv.finrank_eq]
    exact @AlgebraicGeometry.standardTamelyRamifiedAlgebra_finrank C _ inferInstance yC N ⟨hN.ne'⟩
  let : FiniteDimensional KC P := Module.finite_of_finrank_pos (hP.symm ▸ hN)
  intro K₀ L₀ hFieldK₀ hFieldL₀ algK₀KC algK₀L₀ finiteK₀L₀ galoisK₀L₀
    m hm hMax Omega algCOmega towerCKCOmega algOmegaP towerKCOmegaP
    pC Q hQPrime hQOver hExact
  let : pC.IsPrime := Ideal.isPrime_of_liesOver Q pC
  have hyCNe : yC ≠ 0 :=
    by
      simpa only [yC, map_zero] using
        (FaithfulSMul.algebraMap_injective A C).ne hy.ne_zero
  have hyC : Prime yC :=
    (Ideal.span_singleton_prime hyCNe).mp inferInstance
  let pA := Ideal.span ({y} : Set A)
  have hpMap : pA.map (algebraMap A C) = pC := by
    simp only [pA, pC, yC, Ideal.map_span, Set.image_singleton]
  let : CharZero (A ⧸ pC.under A) := by
    have hUnder : pC.under A = pA := by
      rw [← hpMap]
      exact Ideal.comap_map_eq_self_of_faithfullyFlat (B := C) pA
    rw [hUnder]
    exact hCharZero
  let : CharZero (C ⧸ pC) := charZero_of_injective_algebraMap
    (Ideal.algebraMap_quotient_injective (R := A) (A := C) (I := pC))
  have hRamLe : N ≤ Module.finrank KC Omega := by
    rw [← hExact]
    exact Nat.le_of_dvd Module.finrank_pos
      (normalization_ramificationIdx_dvd_finrank_of_prime_isHausdorff
        (A := C) (K := KC) (L := Omega) yC hyC Q)
  let i : Omega →ₗ[KC] P := (Algebra.linearMap Omega P).restrictScalars KC
  have hi : Function.Injective i := (algebraMap Omega P).injective
  have heq : Module.finrank KC Omega = Module.finrank KC P :=
    le_antisymm (i.finrank_le_finrank_of_injective hi) (hP.le.trans hRamLe)
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank heq).mp hi⟩

end EtaleFundamentalGroups.Kummer

end
