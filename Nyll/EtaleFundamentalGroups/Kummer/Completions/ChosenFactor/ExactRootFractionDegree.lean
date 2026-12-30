/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Completions.FiniteEtale.ChosenFactorCoordinates
import StacksFrontier.RingTheory.DiscreteValuationRing.Unramified
import Mathlib.RingTheory.Smooth.Flat
public import Nyll.EtaleFundamentalGroups.Kummer.SelectedRoot.Exact.DegreeSandwich
public import Nyll.EtaleFundamentalGroups.Kummer.SelectedRoot.Intermediate.ExponentUnit

/-!
# Exact fraction degree of a complete chosen one-root factor

Let `A` be a complete DVR, let

`B = A[X] / (X ^ N - varpi)`,

and let `D / B` be the uniquely chosen local factor of a finite etale
algebra.  Complete finite-etale residue classification writes `D` as the
base change of `B` to the explicit finite residue lift `C / A`.  Over `C`
this is the literal one-root algebra, so its fraction field has degree `N`
over `Frac(C)`.

The result below produces the tensor coordinate and the degree equality.  It
does not assume a comparison equivalence, a fraction-field degree, or a
right-map bijectivity statement.  In particular, it is suitable for the
exact-degree half of the selected-root sandwich after the finite-etale
residue diagonal.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

universe u

/-- The scalar action of the composite algebra map satisfies the scalar-tower law. -/
theorem compositeAlgebra_toSMul_isScalarTower
    {C K E : Type u}
    [CommRing C] [CommRing K] [CommRing E]
    [Algebra C K] [Algebra K E] :
    @IsScalarTower C K E
      (inferInstance : Algebra C K).toSMul
      (inferInstance : Algebra K E).toSMul
      (((algebraMap K E).comp (algebraMap C K)).toAlgebra).toSMul := by
  refine @IsScalarTower.of_algebraMap_eq C K E
    _ _ _ (inferInstance : Algebra C K)
      (inferInstance : Algebra K E)
      ((algebraMap K E).comp (algebraMap C K)).toAlgebra ?_
  intro x
  rfl

/-- A local étale residue lift of a complete DVR is a DVR with the
image of any chosen uniformizer as uniformizer. -/
theorem finiteEtaleResidueLift_dvr_prime
    {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (l : Type u) [Field l] [Algebra (IsLocalRing.ResidueField A) l]
    [Module.Finite (IsLocalRing.ResidueField A) l]
    [Algebra.IsSeparable (IsLocalRing.ResidueField A) l]
    {varpi : A} (hvarpi : Prime varpi) :
    let C := Stacks.ArtinianGaloisLift.Lift A l
    ∃ _ : IsDomain C, IsDiscreteValuationRing C ∧ Prime (algebraMap A C varpi) := by
  intro C
  let : Algebra.IsIntegral A C := Algebra.IsIntegral.of_finite A C
  let : IsLocalHom (algebraMap A C) := Algebra.IsIntegral.isLocalHom A C
  obtain ⟨hdom, hdvr, hirr, _⟩ :=
    IsDiscreteValuationRing.of_formallyUnramified (S := C) hvarpi.irreducible
  exact ⟨hdom, hdvr, hirr.prime⟩

/-- The composite `C → D → Frac(D)` attached to a `C`-algebra
equivalence `R ≃ D`.  Naming it keeps the scalar maps used by the induced
fraction-field equivalence definitionally stable. -/
@[reducible]
noncomputable def fractionRingTargetBaseAlgebraOfAlgEquiv
    {C R D : Type u}
    [CommRing C] [CommRing R] [CommRing D]
    [Algebra C R] [Algebra C D] [IsDomain D]
    (_e : R ≃ₐ[C] D) : Algebra C (FractionRing D) :=
  ((algebraMap D (FractionRing D)).comp (algebraMap C D)).toAlgebra

/-- The preceding composite is faithful when the source coordinate algebra
is faithful over `C`. -/
theorem fractionRingTargetBaseAlgebraOfAlgEquiv_faithfulSMul
    {C R D : Type u}
    [CommRing C] [IsDomain C]
    [CommRing R] [IsDomain R] [Algebra C R] [FaithfulSMul C R]
    [CommRing D] [IsDomain D] [Algebra C D]
    (e : R ≃ₐ[C] D) :
    let hBase : Algebra C (FractionRing D) :=
      fractionRingTargetBaseAlgebraOfAlgEquiv e
    @FaithfulSMul C (FractionRing D) hBase.toSMul := by
  intro hBase
  apply (faithfulSMul_iff_algebraMap_injective C (FractionRing D)).mpr
  have hCD : Function.Injective (algebraMap C D) := by
    intro x y hxy
    apply FaithfulSMul.algebraMap_injective C R
    apply e.injective
    simpa only [e.commutes] using hxy
  change Function.Injective
    ((algebraMap D (FractionRing D)).comp (algebraMap C D))
  exact (IsFractionRing.injective D (FractionRing D)).comp hCD

/-- The named composite is the canonical scalar tower through `D`. -/
theorem fractionRingTargetBaseAlgebraOfAlgEquiv_isScalarTower
    {C R D : Type u}
    [CommRing C] [CommRing R]
    [CommRing D] [IsDomain D]
    [Algebra C R] [Algebra C D]
    (e : R ≃ₐ[C] D) :
    let hBase : Algebra C (FractionRing D) :=
      fractionRingTargetBaseAlgebraOfAlgEquiv e
    @IsScalarTower C D (FractionRing D)
      (inferInstance : Algebra C D).toSMul
      (inferInstance : Algebra D (FractionRing D)).toSMul hBase.toSMul := by
  intro hBase
  exact IsScalarTower.of_algebraMap_eq' rfl

/-- The fraction-field algebra over `Frac(C)` induced by a faithful
`C`-coordinate equivalence. -/
@[reducible]
noncomputable def fractionRingAlgebraOfAlgEquiv
    {C R D : Type u}
    [CommRing C] [IsDomain C]
    [CommRing R] [IsDomain R] [Algebra C R] [FaithfulSMul C R]
    [CommRing D] [IsDomain D] [Algebra C D]
    (e : R ≃ₐ[C] D) : Algebra (FractionRing C) (FractionRing D) := by
  let hBase : Algebra C (FractionRing D) :=
    fractionRingTargetBaseAlgebraOfAlgEquiv e
  let : SMul C (FractionRing D) := hBase.toSMul
  let hFaithful : FaithfulSMul C (FractionRing D) :=
    fractionRingTargetBaseAlgebraOfAlgEquiv_faithfulSMul e
  exact FractionRing.liftAlgebra C (FractionRing D)

/-- The induced fraction-field algebra uses the same composite base action
as the coordinate algebra, so the two maps form a scalar tower. -/
theorem fractionRingAlgebraOfAlgEquiv_isScalarTower
    {C R D : Type u}
    [CommRing C] [IsDomain C]
    [CommRing R] [IsDomain R] [Algebra C R] [FaithfulSMul C R]
    [CommRing D] [IsDomain D] [Algebra C D]
    (e : R ≃ₐ[C] D) :
    let hBase : Algebra C (FractionRing D) :=
      fractionRingTargetBaseAlgebraOfAlgEquiv e
    let hFraction : Algebra (FractionRing C) (FractionRing D) :=
      fractionRingAlgebraOfAlgEquiv e
    @IsScalarTower C (FractionRing C) (FractionRing D)
      (inferInstance : Algebra C (FractionRing C)).toSMul
      hFraction.toSMul hBase.toSMul := by
  intro hBase hFraction
  let : SMul C (FractionRing D) := hBase.toSMul
  let hFaithful : FaithfulSMul C (FractionRing D) :=
    fractionRingTargetBaseAlgebraOfAlgEquiv_faithfulSMul e
  exact FractionRing.isScalarTower_liftAlgebra C (FractionRing D)

/-- The chosen tensor coordinate in the one-root case, rewritten as the
ordinary `AdjoinRoot` coordinate over the finite residue lift. -/
noncomputable def oneRootChosenFactorAlgEquiv
    {A C D : Type u}
    [CommRing A] [CommRing C] [CommRing D]
    [Algebra A C]
    (N : ℕ) (varpi : A)
    [Algebra
      (iteratedRadical A 1 (fun _ : Fin 1 ↦ N) (fun _ : Fin 1 ↦ varpi)) D]
    (eTensor :
      (iteratedRadical A 1 (fun _ : Fin 1 ↦ N) (fun _ : Fin 1 ↦ varpi)
        ⊗[A] C) ≃ₐ[
          iteratedRadical A 1 (fun _ : Fin 1 ↦ N) (fun _ : Fin 1 ↦ varpi)] D) :
    let : Algebra C D := tensorChosenFactorRightAlgebra eTensor
    AdjoinRoot (Polynomial.X ^ N - Polynomial.C (algebraMap A C varpi)) ≃ₐ[C] D := by
  intro sharedDefinitionOwner1
  exact
    (oneIteratedRadicalAlgEquiv C N (algebraMap A C varpi)).symm.trans
      (iteratedRadicalChosenFactorAlgEquiv
        (fun _ : Fin 1 ↦ N) (fun _ : Fin 1 ↦ varpi) eTensor)

/-- A uniquely chosen finite-etale factor over a complete one-root DVR cover
has fraction-field degree exactly the root exponent after the explicit
finite-etale residue diagonal.

The returned `eTensor` is the actual chosen-factor coordinate.  All domain,
DVR, root-coordinate, and fraction-field algebra structures occurring in the
degree equality are source-produced by named definitions above. -/
theorem exists_completeChosenFactor_oneRoot_fractionRing_finrank_eq_exponent
    {A : Type u}
    [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    (hmax : (IsLocalRing.maximalIdeal A).FG)
    (N : ℕ) (hN : 0 < N) (varpi : A) (hvarpi : Prime varpi) :
    let n : Fin 1 → ℕ := fun _ ↦ N
    let a : Fin 1 → A := fun _ ↦ varpi
    let B := iteratedRadical A 1 n a
    letI : IsLocalRing B := isLocalRing_iteratedRadical n a
      (fun _ ↦ hN)
      (fun _ ↦ (IsLocalRing.mem_maximalIdeal varpi).mpr hvarpi.not_isUnit)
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
            isAdicComplete_maximalIdeal_of_finite_local_of_fg (A := A) (B := B) hmax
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
                (fun _ ↦ hN)
                (fun _ ↦
                  (IsLocalRing.mem_maximalIdeal varpi).mpr hvarpi.not_isUnit))
          letI : Module.Finite k kB :=
            Module.Finite.equiv eResidue.toLinearEquiv
          letI : Module.Finite k l := Module.Finite.trans kB l
          letI : Algebra.IsSeparable k kB :=
            AlgEquiv.Algebra.isSeparable eResidue
          letI : Algebra.IsSeparable k l :=
            Algebra.IsSeparable.trans k kB l
          let C := Stacks.ArtinianGaloisLift.Lift A l
          letI : IsDomain C :=
            (finiteEtaleResidueLift_dvr_prime l hvarpi).choose
          letI : IsDiscreteValuationRing C :=
            (finiteEtaleResidueLift_dvr_prime l hvarpi).choose_spec.1
          ∃ eTensor : (B ⊗[A] C) ≃ₐ[B] D,
            letI : Algebra C D := tensorChosenFactorRightAlgebra eTensor
            let varpiC := algebraMap A C varpi
            let Rn := AdjoinRoot (Polynomial.X ^ N - Polynomial.C varpiC)
            let eRoot : Rn ≃ₐ[C] D :=
              oneRootChosenFactorAlgEquiv N varpi eTensor
            letI : IsDomain Rn :=
              isDomain_adjoinRoot_X_pow_sub_C_of_prime hN varpiC
                (finiteEtaleResidueLift_dvr_prime l hvarpi).choose_spec.2
            letI : IsDomain D := eRoot.symm.toMulEquiv.isDomain Rn
            letI : Module.Free C Rn :=
              @AlgebraicGeometry.standardTamelyRamifiedAlgebra_free _ _ varpiC _ ⟨hN.ne'⟩
            letI : FaithfulSMul C Rn := inferInstance
            letI : Algebra C (FractionRing D) :=
              fractionRingTargetBaseAlgebraOfAlgEquiv eRoot
            letI : Algebra (FractionRing C) (FractionRing D) :=
              fractionRingAlgebraOfAlgEquiv eRoot
            Module.finrank (FractionRing C) (FractionRing D) = N := by
  dsimp only
  intro D _ _ _ _ _ _ q _ _ hunique
  let n : Fin 1 → ℕ := fun _ ↦ N
  let a : Fin 1 → A := fun _ ↦ varpi
  have hn : ∀ i, 0 < n i := fun _ ↦ hN
  have ha : ∀ i, a i ∈ IsLocalRing.maximalIdeal A :=
    fun _ ↦ (IsLocalRing.mem_maximalIdeal varpi).mpr hvarpi.not_isUnit
  let B := iteratedRadical A 1 n a
  let : IsLocalRing B := isLocalRing_iteratedRadical n a hn ha
  let : Module.Finite A B := finite_iteratedRadical n a hn
  let : Module.FaithfullyFlat A B := faithfullyFlat_iteratedRadical n a hn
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
      (residueFieldMap_bijective_iteratedRadical n a hn ha)
  let : Module.Finite k kB :=
    Module.Finite.equiv eResidue.toLinearEquiv
  let : Module.Finite k l := Module.Finite.trans kB l
  let : Algebra.IsSeparable k kB :=
    AlgEquiv.Algebra.isSeparable eResidue
  let : Algebra.IsSeparable k l := Algebra.IsSeparable.trans k kB l
  let C := Stacks.ArtinianGaloisLift.Lift A l
  let : IsDomain C :=
    (finiteEtaleResidueLift_dvr_prime l hvarpi).choose
  let : IsDiscreteValuationRing C :=
    (finiteEtaleResidueLift_dvr_prime l hvarpi).choose_spec.1
  let eTensor := Classical.choose
    (exists_iteratedRadicalChosenFactorAlgEquiv_of_fg
      hmax n a hn ha (D := D) q hunique)
  refine ⟨eTensor, ?_⟩
  let : Algebra C D := tensorChosenFactorRightAlgebra eTensor
  let varpiC := algebraMap A C varpi
  have hvarpiC : Prime varpiC :=
    (finiteEtaleResidueLift_dvr_prime l hvarpi).choose_spec.2
  let Rn := AdjoinRoot (Polynomial.X ^ N - Polynomial.C varpiC)
  let eRoot : Rn ≃ₐ[C] D :=
    oneRootChosenFactorAlgEquiv N varpi eTensor
  let : IsDomain Rn :=
    isDomain_adjoinRoot_X_pow_sub_C_of_prime hN varpiC hvarpiC
  let : IsDomain D := eRoot.symm.toMulEquiv.isDomain Rn
  let : Module.Free C Rn :=
    @AlgebraicGeometry.standardTamelyRamifiedAlgebra_free _ _ varpiC _ ⟨hN.ne'⟩
  let : FaithfulSMul C Rn := inferInstance
  let KD := FractionRing D
  let KC := FractionRing C
  let Froot := FractionRing Rn
  let : Algebra C KD := fractionRingTargetBaseAlgebraOfAlgEquiv eRoot
  let : SMul C KD := (fractionRingTargetBaseAlgebraOfAlgEquiv eRoot).toSMul
  let : @FaithfulSMul C KD
      (fractionRingTargetBaseAlgebraOfAlgEquiv eRoot).toSMul :=
    fractionRingTargetBaseAlgebraOfAlgEquiv_faithfulSMul eRoot
  let : @IsScalarTower C D KD
      (inferInstance : Algebra C D).toSMul
      (inferInstance : Algebra D KD).toSMul
      (fractionRingTargetBaseAlgebraOfAlgEquiv eRoot).toSMul :=
    fractionRingTargetBaseAlgebraOfAlgEquiv_isScalarTower eRoot
  let : Algebra KC KD := fractionRingAlgebraOfAlgEquiv eRoot
  let : SMul KC KD := (fractionRingAlgebraOfAlgEquiv eRoot).toSMul
  let : IsScalarTower C KC KD :=
    fractionRingAlgebraOfAlgEquiv_isScalarTower eRoot
  let eRefl : Rn ≃ₐ[C] Rn := AlgEquiv.refl
  let : Algebra C Froot :=
    fractionRingTargetBaseAlgebraOfAlgEquiv eRefl
  let : SMul C Froot :=
    (fractionRingTargetBaseAlgebraOfAlgEquiv eRefl).toSMul
  let : @FaithfulSMul C Froot
      (fractionRingTargetBaseAlgebraOfAlgEquiv eRefl).toSMul :=
    fractionRingTargetBaseAlgebraOfAlgEquiv_faithfulSMul eRefl
  let : @IsScalarTower C Rn Froot
      (inferInstance : Algebra C Rn).toSMul
      (inferInstance : Algebra Rn Froot).toSMul
      (fractionRingTargetBaseAlgebraOfAlgEquiv eRefl).toSMul :=
    fractionRingTargetBaseAlgebraOfAlgEquiv_isScalarTower eRefl
  let : Algebra KC Froot := fractionRingAlgebraOfAlgEquiv eRefl
  let : SMul KC Froot := (fractionRingAlgebraOfAlgEquiv eRefl).toSMul
  let : IsScalarTower C KC Froot :=
    fractionRingAlgebraOfAlgEquiv_isScalarTower eRefl
  let eFrac : Froot ≃ₐ[KC] KD :=
    IsFractionRing.fieldEquivOfAlgEquiv KC Froot KD eRoot
  have hRootDegree : Module.finrank KC Froot = N :=
    pureRadicalFractionField_finrank_eq_exponent
      (V := C) (K := KC) (F := Froot) hN varpiC
  calc
    Module.finrank KC KD = Module.finrank KC Froot :=
      eFrac.toLinearEquiv.finrank_eq.symm
    _ = N := hRootDegree

end EtaleFundamentalGroups.Kummer

end
