/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Adjoin.Polynomial.Transcendental
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Nyll.AlgebraicCurves.Places.Basic
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Algebraic.Basic
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Data.Int.CharZero
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Separable
import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional
import Nyll.ValuedFieldTheory.Valuation.Subring.Nonunits

/-!
# Lifting a point over a valuation ring of constants

Apply going down to A[X] → B along the kernel of evaluation at the prescribed
constant. The resulting domain quotient of B is integral over A, so it is A
itself. A valuation dominating this prime has the desired specializations.
-/

public section

open Polynomial IsLocalRing AlgebraicCurve

namespace AlgebraicCurves.Places.Proofs.Place_exists_of_isPrime_over_valuationSubring

private theorem integralSurjection {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
    (D : Type*) [CommRing D] [IsDomain D] [Algebra A D] [FaithfulSMul A D]
    [Algebra.IsIntegral A D] : Function.Surjective (algebraMap A D) := by
  have : Algebra.IsAlgebraic A D := Algebra.IsIntegral.isAlgebraic
  let i : D →ₐ[A] K := IsAlgClosed.lift
  let : Algebra D K := i.toRingHom.toAlgebra
  have : IsScalarTower A D K := IsScalarTower.of_algebraMap_eq' i.comp_algebraMap.symm
  have inj : Function.Injective i.toRingHom :=
    Algebra.IsAlgebraic.injective_tower_top (R := A) D
      (show Function.Injective (algebraMap A K) from Subtype.val_injective)
  intro x
  have integral : IsIntegral A (i x) := (Algebra.IsIntegral.isIntegral (R := A) x).map i
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp integral
  exact ⟨a, inj ((i.commutes a).trans ha)⟩

private theorem horizontalPrime {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
    {B : Type*} [CommRing B] [IsDomain B] (c : A →+* B) (e : A[X] →+* B)
    (constants : ∀ a, e (C a) = c a) (inj : Function.Injective e) (integral : e.IsIntegral)
    (Q : Ideal B) [Q.IsPrime] (a : A) (point : e X - c a ∈ Q) :
    ∃ P : Ideal B, P.IsPrime ∧ P ≤ Q ∧ e X - c a ∈ P ∧
      (∀ x, c x ∈ P → x = 0) ∧ ∀ b : B, ∃ x, b - c x ∈ P := by
  let : Algebra A[X] B := e.toAlgebra
  have : FaithfulSMul A[X] B := (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  have : Algebra.IsIntegral A[X] B := ⟨integral⟩
  let p := RingHom.ker (evalRingHom a)
  have : p.IsPrime := RingHom.ker_isPrime _
  have incl : p ≤ Q.under A[X] := by
    unfold p
    rw [ker_evalRingHom, Ideal.span_le, Set.singleton_subset_iff]
    change e (X - C a) ∈ Q
    rwa [map_sub, constants]
  obtain ⟨P, le, prime, lies⟩ :=
    Ideal.exists_ideal_le_liesOver_of_le (p := p) (q := Q.under A[X]) Q incl
  have test (g : A[X]) : e g ∈ P ↔ eval a g = 0 := by
    exact (P.mem_of_liesOver p g).symm
  have hor : e X - c a ∈ P := by
    rw [← constants, ← map_sub, test, eval_sub, eval_X, eval_C, sub_self]
  have faithful (x : A) (hx : c x ∈ P) : x = 0 := by
    rw [← constants, test, eval_C] at hx
    exact hx
  refine ⟨P, prime, le, hor, faithful, ?_⟩
  let q := Ideal.Quotient.mk P
  let i := q.comp c
  let : Algebra A (B ⧸ P) := i.toAlgebra
  have : FaithfulSMul A (B ⧸ P) := by
    rw [faithfulSMul_iff_algebraMap_injective, injective_iff_map_eq_zero]
    exact fun x hx => faithful x (Ideal.Quotient.eq_zero_iff_mem.mp hx)
  have factor : q.comp e = i.comp (evalRingHom a) := by
    apply Polynomial.ringHom_ext
    · intro x
      change q (e (C x)) = i (eval a (C x))
      rw [constants, eval_C]
      rfl
    · change q (e X) = i (eval a X)
      rw [eval_X]
      exact Ideal.Quotient.eq.mpr hor
  have : Algebra.IsIntegral A (B ⧸ P) := by
    constructor
    intro y
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h := (integral b).map q
    rw [factor] at h
    exact RingHom.IsIntegralElem.of_comp h
  intro b
  obtain ⟨x, hx⟩ := integralSurjection A (B ⧸ P) (q b)
  exact ⟨x, Ideal.Quotient.eq.mp hx.symm⟩

private theorem centered {F : Type*} [Field F] (B : Subring F) (P : Ideal B) [P.IsPrime] :
    ∃ O : ValuationSubring F, (∀ b : B, (b : F) ∈ O) ∧
      ∀ b : B, (b : F) ∈ O.nonunits ↔ b ∈ P := by
  let D := Localization.AtPrime P
  have units (s : P.primeCompl) : IsUnit (B.subtype s) :=
    isUnit_iff_ne_zero.mpr fun h =>
      nonZeroDivisors.ne_zero (P.primeCompl_le_nonZeroDivisors s.property) (Subtype.ext h)
  let f : D →+* F := IsLocalization.lift units
  obtain ⟨O, mem, localMap⟩ := IsLocalRing.exists_factor_valuationRing f
  let r : D →+* O := f.codRestrict O.toSubring mem
  have : IsLocalHom r := localMap
  have eq (b : B) : (r (algebraMap B D b) : F) = b := IsLocalization.lift_eq units b
  refine ⟨O, fun b => eq b ▸ (r (algebraMap B D b)).property, fun b => ?_⟩
  rw [← eq b, O.coe_mem_nonunits_iff]
  change algebraMap B D b ∈ (maximalIdeal O).comap r ↔ _
  erw [maximalIdeal_comap r, IsLocalization.AtPrime.to_map_mem_maximal_iff D P b]

private theorem integralFromCoefficients {R D F : Type*} [CommRing R] [CommRing D] [Field F]
    (e : R →+* D) (f : D →+* F) (hf : Function.Injective f)
    (inj : Function.Injective (f.comp e)) (S : Subring F) (incl : S ≤ (f.comp e).range)
    (hint : ∀ d : D, IsIntegral S (f d)) : e.IsIntegral := by
  let g := f.comp e
  let u : R ≃+* g.range := RingEquiv.ofBijective g.rangeRestrict
    ⟨fun _ _ h => inj (congrArg Subtype.val h), g.rangeRestrict_surjective⟩
  let h := u.symm.toRingHom.comp (Subring.inclusion incl)
  have eq : g.comp h = algebraMap S F := by
    apply RingHom.ext
    intro x
    exact congrArg Subtype.val (u.apply_symm_apply (Subring.inclusion incl x))
  intro d
  apply RingHom.IsIntegralElem.of_map (g := f) hf
  have mem : (g.comp h).IsIntegralElem (f d) := by
    rw [eq]
    exact hint d
  exact RingHom.IsIntegralElem.of_comp mem

theorem _root_.AlgebraicCurve.Place.exists_of_isPrime_over_valuationSubring {K F : Type*} [Field K]
  [Field F]
    [Algebra K F] [IsAlgClosed K] (A : ValuationSubring K) {j : F} (hj : Transcendental K j)
    [FiniteDimensional (IntermediateField.adjoin K ({j} : Set F)) F]
    [Algebra.IsSeparable (IntermediateField.adjoin K ({j} : Set F)) F]
    {B : Subring F} (hconst : ∀ a : A, algebraMap K F a ∈ B) (hjB : j ∈ B)
    (hint : ∀ b : B,
      IsIntegral (Subring.closure (Set.range ((algebraMap K F).comp A.subtype) ∪ {j})) (b : F))
    (𝔮 : Ideal B) [𝔮.IsPrime]
    (h𝔮A : ∀ a : A, a ∈ IsLocalRing.maximalIdeal A → (⟨algebraMap K F a, hconst a⟩ : B) ∈ 𝔮)
    (a₀ : A) (hja : (⟨j, hjB⟩ : B) - ⟨algebraMap K F a₀, hconst a₀⟩ ∈ 𝔮) :
    ∃ w : AlgebraicCurve.Place K F,
      0 < w.ord (j - algebraMap K F a₀) ∧
      ∀ b : B, b ∈ 𝔮 ↔ ∃ a : A, a ∈ IsLocalRing.maximalIdeal A ∧
        ((b : F) - algebraMap K F a) ∈ w.toValuationSubring.nonunits := by
  let c := ((algebraMap K F).comp A.subtype).codRestrict B hconst
  let : Algebra A B := c.toAlgebra
  let e := (aeval (R := A) (⟨j, hjB⟩ : B)).toRingHom
  have ec (a : A) : e (C a) = c a := aeval_C (R := A) (⟨j, hjB⟩ : B) a
  have ex : e X = ⟨j, hjB⟩ := aeval_X (R := A) (⟨j, hjB⟩ : B)
  have inject : Function.Injective (B.subtype.comp e) := by
    have eq : B.subtype.comp e = (aeval (R := A) j).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro a
        rw [RingHom.comp_apply, ec]
        exact (aeval_C (R := A) j a).symm
      · rw [RingHom.comp_apply, ex]
        exact (aeval_X (R := A) j).symm
    rw [eq]
    have tr : Transcendental A j := fun h =>
      hj (h.extendScalars (show Function.Injective (algebraMap A K) from Subtype.val_injective))
    exact transcendental_iff_injective.mp tr
  have integral : e.IsIntegral := by
    refine integralFromCoefficients e B.subtype B.subtype_injective inject _ ?_ hint
    rw [Subring.closure_le]
    rintro _ (⟨a, rfl⟩ | rfl)
    · exact ⟨C a, congrArg B.subtype (ec a)⟩
    · exact ⟨X, congrArg B.subtype ex⟩
  obtain ⟨P, prime, le, point, faithful, reduce⟩ :=
    horizontalPrime A c e ec (fun _ _ h => inject (congrArg B.subtype h))
      integral 𝔮 a₀ (by rw [ex]; exact hja)
  rw [ex] at point
  obtain ⟨O, mem, center⟩ := centered B P
  have constants (k : K) : algebraMap K F k ∈ O := by
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) k
    rw [map_div₀, div_eq_mul_inv]
    exact mul_mem (mem (c a)) (O.inv_mem_of_not_mem_nonunits
      (fun bad => nonZeroDivisors.ne_zero hb (faithful b ((center (c b)).mp bad))))
  have van : j - algebraMap K F (a₀ : K) ∈ O.nonunits := (center _).mpr point
  have nz : j - algebraMap K F (a₀ : K) ≠ 0 :=
    sub_ne_zero.mpr fun eq => hj (eq.symm ▸ isAlgebraic_algebraMap (a₀ : K))
  let w : Place K F := ⟨O, constants, O.ne_top_of_mem_nonunits van nz,
    ValuationSubring.isPrincipalIdealRing_of_finiteDimensional_adjoin j O constants
      (O.ne_top_of_mem_nonunits van nz)⟩
  refine ⟨w, ?_, fun b => ?_⟩
  · exact ((w.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos
      (O.nonunits_subset van)).mp (O.coe_mem_nonunits_iff.mp van)).resolve_left nz
  · constructor
    · intro hb
      obtain ⟨a, ha⟩ := reduce b
      have constMem := 𝔮.sub_mem hb (le ha)
      rw [sub_sub_cancel] at constMem
      refine ⟨a, (IsLocalRing.mem_maximalIdeal _).mpr ?_, (center _).mpr ha⟩
      exact fun h => (inferInstance : 𝔮.IsPrime).ne_top (𝔮.eq_top_of_isUnit_mem constMem (h.map c))
    · rintro ⟨a, ha, diff⟩
      have hm := 𝔮.add_mem (le ((center (b - c a)).mp diff)) (show c a ∈ 𝔮 from h𝔮A a ha)
      rwa [sub_add_cancel] at hm

end AlgebraicCurves.Places.Proofs.Place_exists_of_isPrime_over_valuationSubring

open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia
  instIsScalarTowerResidueFieldRestrictPushforward
  instAlgebraResidueFieldRestrictPushforward
  instIsLocalHomRestrictInclusion
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
  AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single
  AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber
  AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward
  AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom
  AlgebraicCurve.Pic0.coe_pullbackDegZeroHom
