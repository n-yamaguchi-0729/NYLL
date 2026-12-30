/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.Places.ValuationRings.BasicValuationSubringFiniteDimensional
public import Nyll.AlgebraicCurves.Places.Restriction.AlgEquivSmulEqRestrictEq
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Nyll.ValuedFieldTheory.Valuation.ComapResidueCharacteristic
import Nyll.ValuedFieldTheory.Valuation.Subring.Nonunits

import Nyll.AlgebraicCurves.Places.Rational.Basic
import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.EqValuationSubringAtPrime

/-!
# Realizing two places over the same rational coordinate

On the rational subfield, both restrictions are the localization at X − j₀.
An embedding over this coordinate can therefore be adjusted by a Galois
automorphism to give the requested prolongation.
-/

public section

namespace AlgebraicCurves.Places.Proofs.Place_exists_valuationSubring_algHom_apply_eq_forall_mem_iff
open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal

noncomputable section

namespace AlgebraicCurve
open _root_.AlgebraicCurve
namespace PlaceRealisation

open IsLocalRing Polynomial
open scoped IntermediateField Pointwise

section Chevalley

variable {Ω : Type*} [Field Ω] {Ω' : Type*} [Field Ω'] [Algebra Ω Ω']

theorem exists_valuationSubring_over (A : ValuationSubring Ω) :
    ∃ O : ValuationSubring Ω', ∀ a : Ω, algebraMap Ω Ω' a ∈ O ↔ a ∈ A := by
  let f := algebraMap Ω Ω'
  obtain ⟨O, mem, loc⟩ := IsLocalRing.exists_factor_valuationRing (f.comp A.subtype)
  let i : A →+* O := (f.comp A.subtype).codRestrict O.toSubring mem
  have : IsLocalHom i := loc
  have incl : O.comap f ≤ A := by
    apply ValuationSubring.nonunits_le_nonunits.mp
    intro a ha
    let x : A := ⟨a, A.nonunits_subset ha⟩
    rw [ValuationSubring.mem_nonunits_comap_iff]
    change ((i x : O) : Ω') ∈ O.nonunits
    rw [O.coe_mem_nonunits_iff]
    change x ∈ (maximalIdeal O).comap i
    erw [IsLocalRing.maximalIdeal_comap i, ← A.coe_mem_nonunits_iff]
    exact ha
  exact ⟨O, fun a => ⟨fun h => incl (show a ∈ O.comap f from h), fun h => mem ⟨a, h⟩⟩⟩

theorem mem_nonunits_of_over {A : ValuationSubring Ω} {O : ValuationSubring Ω'}
    (hO : ∀ a : Ω, algebraMap Ω Ω' a ∈ O ↔ a ∈ A) {a : Ω} (ha : a ∈ A.nonunits) :
    algebraMap Ω Ω' a ∈ O.nonunits := by
  have eq : A = O.comap (algebraMap Ω Ω') :=
    (ValuationSubring.ext (O.comap (algebraMap Ω Ω')) A hO).symm
  exact (O.mem_nonunits_comap_iff (algebraMap Ω Ω') a).mp (eq ▸ ha)

end Chevalley

section Nonunits

variable {L : Type*} [Field L] (A : ValuationSubring L)

theorem vs_ne_zero_of_notMem_nonunits {a : L} (ha : a ∉ A.nonunits) : a ≠ 0 :=
  fun eq => ha (eq.symm ▸ A.nonunits.zero_mem)

theorem vs_add_notMem_nonunits {a b : L} (ha : a ∉ A.nonunits) (hb : b ∈ A.nonunits) :
    a + b ∉ A.nonunits := by
  intro both
  have diff := A.nonunits.sub_mem both hb
  rw [add_sub_cancel_right] at diff
  exact ha diff

variable {A} in
theorem vs_mul_mem_nonunits {a x : L} (ha : a ∈ A) (hx : x ∈ A.nonunits) :
    a * x ∈ A.nonunits := by
  rw [mul_comm]
  exact A.mul_mem_nonunits hx ha

variable {A} in
theorem vs_one_notMem_nonunits : (1 : L) ∉ A.nonunits := by
  intro h
  exact (A.mem_nonunits_iff_or.mp h).elim one_ne_zero
    (fun bad => bad (by rw [inv_one]; exact A.one_mem))

end Nonunits

section RationalPlace

variable {L : Type*} [Field L] {M : Type*} [Field M] [Algebra L M]

theorem mem_iff_mem_of_sub_mem_nonunits (t : M) (ht : Transcendental L t) (j₀ : L)
    (V₁ V₂ : ValuationSubring M)
    (hL₁ : ∀ c : L, algebraMap L M c ∈ V₁) (hL₂ : ∀ c : L, algebraMap L M c ∈ V₂)
    (h₁ : t - algebraMap L M j₀ ∈ V₁.nonunits) (h₂ : t - algebraMap L M j₀ ∈ V₂.nonunits)
    (f : M) (hf : f ∈ L⟮t⟯) : f ∈ V₁ ↔ f ∈ V₂ := by
  let e := RatFunc.algEquivOfTranscendental t ht
  let φ : RatFunc L →ₐ[L] M := (IntermediateField.val _).comp e.toAlgHom
  let q := RationalFunctionField.heightOneSpectrumOfIrreducible L (irreducible_X_sub_C j₀)
  have identify (O : ValuationSubring M) (constants : ∀ c : L, algebraMap L M c ∈ O)
      (vanish : t - algebraMap L M j₀ ∈ O.nonunits) :
      O.comap φ.toRingHom = q.valuationSubringAtPrime (RatFunc L) := by
    let U := O.comap φ.toRingHom
    let p := X - C j₀
    let r := algebraMap L[X] (RatFunc L)
    have coord : φ RatFunc.X = t := RatFunc.algEquivOfTranscendental_X t ht
    have nonunit : r p ∈ U.nonunits := by
      rw [ValuationSubring.mem_nonunits_comap_iff]
      change φ (algebraMap L[X] (RatFunc L) (X - C j₀)) ∈ O.nonunits
      rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
        map_sub, coord, φ.commutes]
      exact vanish
    have proper : U ≠ ⊤ := U.ne_top_of_mem_nonunits nonunit
      (RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero j₀))
    have integral (g : L[X]) : r g ∈ U := by
      have tx := add_mem (O.nonunits_subset vanish) (constants j₀)
      rw [sub_add_cancel] at tx
      change φ (algebraMap L[X] (RatFunc L) g) ∈ O
      induction g using Polynomial.induction_on with
      | C a => rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, φ.commutes]; exact constants a
      | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
      | monomial n a _ =>
        rw [map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
          ← RatFunc.algebraMap_eq_C, map_mul, map_pow, coord, φ.commutes]
        exact mul_mem (constants a) (pow_mem tx _)
    obtain ⟨v, eq, center⟩ := U.exists_eq_valuationSubringAtPrime_of_forall_algebraMap_mem
      (R := L[X]) integral proper
    have incl : q.asIdeal ≤ v.asIdeal := (Ideal.span_singleton_le_iff_mem _).mpr
      ((center p).mpr nonunit)
    have same : q = v := IsDedekindDomain.HeightOneSpectrum.ext
      (q.isMaximal.eq_of_le v.isPrime.ne_top incl)
    exact same.symm ▸ eq
  obtain ⟨z, hz⟩ := e.surjective ⟨f, hf⟩
  have value : φ z = f := congrArg Subtype.val hz
  rw [← value]
  exact SetLike.ext_iff.mp ((identify V₁ hL₁ h₁).trans (identify V₂ hL₂ h₂).symm) z

end RationalPlace

section Main

variable {K : Type*} [Field K] {M : Type*} [Field M] [Algebra K M]

theorem exists_algHom_adjoin_simple (t : M) (ht : Transcendental K t)
    {Ω' : Type*} [Field Ω'] [Algebra K Ω'] (j : Ω') (hj : Transcendental K j) :
    ∃ f₀ : K⟮t⟯ →ₐ[K] Ω', f₀ (IntermediateField.AdjoinSimple.gen K t) = j := by
  let ev : RatFunc K →ₐ[K] Ω' :=
    (IntermediateField.val _).comp (RatFunc.algEquivOfTranscendental j hj).toAlgHom
  refine ⟨ev.comp (RatFunc.algEquivOfTranscendental t ht).symm.toAlgHom, ?_⟩
  change ev ((RatFunc.algEquivOfTranscendental t ht).symm
    (IntermediateField.AdjoinSimple.gen K t)) = j
  rw [RatFunc.algEquivOfTranscendental_symm_gen]
  exact RatFunc.algEquivOfTranscendental_X j hj

theorem mem_nonunits_of_ord_pos {F : Type*} [Field F] [Algebra K F] (v : Place K F) {f : F}
    (h : 0 < v.ord f) : f ∈ v.toValuationSubring.nonunits := by
  obtain ⟨mem, vanish⟩ := v.vanishesAt_iff.mpr (Or.inr h)
  exact v.toValuationSubring.coe_mem_nonunits_iff.mpr vanish

private theorem embedCoordinate (t : M) (ht : Transcendental K t)
    [FiniteDimensional K⟮t⟯ M] {E : Type*} [Field E] [Algebra K E] [IsAlgClosed E]
    (x : E) (hx : Transcendental K x) : ∃ i : M →ₐ[K] E, i t = x := by
  obtain ⟨u, hu⟩ := exists_algHom_adjoin_simple t ht x hx
  let : Algebra K⟮t⟯ E := u.toRingHom.toAlgebra
  have : IsScalarTower K K⟮t⟯ E := IsScalarTower.of_algebraMap_eq' u.comp_algebraMap.symm
  have : Algebra.IsAlgebraic K⟮t⟯ M := Algebra.IsAlgebraic.of_finite _ _
  let i : M →ₐ[K⟮t⟯] E := IsAlgClosed.lift
  exact ⟨i.restrictScalars K, (i.commutes (IntermediateField.AdjoinSimple.gen K t)).trans hu⟩

theorem exists_valuationSubring_algHom (t : M) (ht : Transcendental K t)
    [FiniteDimensional K⟮t⟯ M] [IsGalois K⟮t⟯ M]
    (W₀ : Place K M) (j₀ : K) (hW₀ : t - algebraMap K M j₀ ∈ W₀.toValuationSubring.nonunits)
    {Ω : Type*} [Field Ω] [Algebra K Ω] (W : Place K Ω) (j : Ω) (hj : Transcendental K j)
    (hjW : j - algebraMap K Ω j₀ ∈ W.toValuationSubring.nonunits)
    (Ω' : Type*) [Field Ω'] [IsAlgClosed Ω'] [Algebra K Ω'] [Algebra Ω Ω']
    [IsScalarTower K Ω Ω'] :
    ∃ (O : ValuationSubring Ω') (ι : M →ₐ[K] Ω'),
      (∀ a : Ω, algebraMap Ω Ω' a ∈ O ↔ a ∈ W.toValuationSubring) ∧
      ι t = algebraMap Ω Ω' j ∧
      ∀ m : M, ι m ∈ O ↔ m ∈ W₀.toValuationSubring := by
  obtain ⟨O, extend⟩ := exists_valuationSubring_over (Ω' := Ω') W.toValuationSubring
  have trans : Transcendental K (algebraMap Ω Ω' j) := fun h =>
    hj ((isAlgebraic_algHom_iff (IsScalarTower.toAlgHom K Ω Ω') (algebraMap Ω Ω').injective).mp h)
  obtain ⟨i, hi⟩ := embedCoordinate t ht _ trans
  let U := O.comap i.toRingHom
  have over (a : K) : algebraMap K M a ∈ U := by
    change i (algebraMap K M a) ∈ O
    rw [i.commutes, IsScalarTower.algebraMap_apply K Ω Ω', extend]
    exact W.algebraMap_mem' a
  have center : t - algebraMap K M j₀ ∈ U.nonunits := by
    rw [ValuationSubring.mem_nonunits_comap_iff]
    change i (t - algebraMap K M j₀) ∈ O.nonunits
    rw [map_sub, hi, i.commutes, IsScalarTower.algebraMap_apply K Ω Ω', ← map_sub]
    exact mem_nonunits_of_over extend hjW
  have nz : t - algebraMap K M j₀ ≠ 0 :=
    sub_ne_zero.mpr fun eq => ht (eq.symm ▸ isAlgebraic_algebraMap j₀)
  obtain ⟨v, eq⟩ := Place.exists_of_valuationSubring_of_finiteDimensional t U over
    (U.ne_top_of_mem_nonunits center nz)
  have same : v.restrict K⟮t⟯ = W₀.restrict K⟮t⟯ := by
    apply Place.ext
    rw [Place.restrict_toValuationSubring, Place.restrict_toValuationSubring, eq]
    exact ValuationSubring.ext _ _ fun z =>
      mem_iff_mem_of_sub_mem_nonunits t ht j₀ U W₀.toValuationSubring
        over W₀.algebraMap_mem' center hW₀ z z.property
  obtain ⟨σ, move⟩ := Place.exists_algEquiv_smul_eq_of_restrict_eq W₀ v same
  let τ := σ.restrictScalars K
  refine ⟨O, i.comp τ.toAlgHom, extend, ?_, fun m => ?_⟩
  · have fixes : τ t = t := σ.commutes (IntermediateField.AdjoinSimple.gen K t)
    exact (congrArg i fixes).trans hi
  · change τ m ∈ U ↔ _
    rw [← eq, ← move]
    exact SemilinearAut.mem_translated_ring (SemilinearAut.ofAlgAut τ) W₀.toValuationSubring m

end Main

end PlaceRealisation
end AlgebraicCurve

end

open _root_.AlgebraicCurve AlgebraicCurve in
open scoped IntermediateField in
universe u v w x in
theorem _root_.AlgebraicCurve.Place.exists_valuationSubring_algHom_apply_eq_forall_mem_iff
    {K : Type u} [Field K] {M : Type v} [Field M] [Algebra K M]
    (t : M) (ht : Transcendental K t) [FiniteDimensional K⟮t⟯ M] [IsGalois K⟮t⟯ M]
    (W₀ : Place K M) (j₀ : K) (hW₀ : t - algebraMap K M j₀ ∈ W₀.toValuationSubring.nonunits)
    {Ω : Type w} [Field Ω] [Algebra K Ω] (W : Place K Ω) (j : Ω) (hj : Transcendental K j)
    (hjW : j - algebraMap K Ω j₀ ∈ W.toValuationSubring.nonunits)
    (Ω' : Type x) [Field Ω'] [IsAlgClosed Ω'] [Algebra K Ω'] [Algebra Ω Ω']
    [IsScalarTower K Ω Ω'] :
    ∃ (O : ValuationSubring Ω') (ι : M →ₐ[K] Ω'),
      (∀ a : Ω, algebraMap Ω Ω' a ∈ O ↔ a ∈ W.toValuationSubring) ∧
      ι t = algebraMap Ω Ω' j ∧
      ∀ m : M, ι m ∈ O ↔ m ∈ W₀.toValuationSubring :=
  AlgebraicCurve.PlaceRealisation.exists_valuationSubring_algHom t ht W₀ j₀ hW₀ W j hj hjW Ω'
end AlgebraicCurves.Places.Proofs.Place_exists_valuationSubring_algHom_apply_eq_forall_mem_iff

open _root_.AlgebraicCurve.Place in
attribute [-instance]
  AlgebraicCurve.instFundamentalIdentityOfSumRamificationInertia
  instIsScalarTowerResidueFieldRestrictPushforward
  instAlgebraResidueFieldRestrictPushforward
  instIsLocalHomRestrictInclusion
  AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupPic0
  AlgebraicCurve.SemilinearAut.instDistribMulActionSubtypeProdRingAutMemSubgroupDivisor
  AlgebraicCurve.Pic0.instModuleZModTorsion
  AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPlace
  AlgebraicCurve.SemilinearAut.instDistribMulActionTorsion
  AlgebraicCurve.SemilinearAut.instSMulSubtypeProdRingAutMemSubgroupPic0
  AlgebraicCurve.SemilinearAut.instSMulTorsion
  AlgebraicCurve.SemilinearAut.instMulActionSubtypeProdRingAutMemSubgroupPlace
  AlgebraicCurve.SemilinearAut.instSMulCommClassZModTorsion
  AlgebraicCurve.SemilinearAut.instMulSemiringActionSubtypeProdRingAutMemSubgroup
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp] AlgebraicCurve.Divisor.mapRestrict_single
  AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion
  AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring
  AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue
  AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom
  AlgebraicCurve.SemilinearAut.toRingAut_inv AlgebraicCurve.SemilinearAut.smul_def
  AlgebraicCurve.SemilinearAut.smul_single AlgebraicCurve.SemilinearAut.smul_toValuationSubring
  AlgebraicCurve.SemilinearAut.baseAut_inv AlgebraicCurve.SemilinearAut.baseAut_ofAlgAut
  AlgebraicCurve.SemilinearAut.toRingAut_ofAlgAut AlgebraicCurve.SemilinearAut.toRingAut_one
  AlgebraicCurve.SemilinearAut.deg_smul AlgebraicCurve.SemilinearAut.degree_smul
  AlgebraicCurve.SemilinearAut.coe_degZeroSMulHom AlgebraicCurve.SemilinearAut.baseAut_mul
  AlgebraicCurve.SemilinearAut.coe_smulValuationSubringEquiv_apply
  AlgebraicCurve.SemilinearAut.baseAut_one AlgebraicCurve.SemilinearAut.ofAlgAut_smul
  AlgebraicCurve.SemilinearAut.coe_torsion_smul AlgebraicCurve.SemilinearAut.toRingAut_mul
  AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver
  AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply
  AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
