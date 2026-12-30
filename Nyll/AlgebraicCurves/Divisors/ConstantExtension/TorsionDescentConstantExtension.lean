/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.ConstantDescent
public import Nyll.AlgebraicCurves.Divisors.ConstantExtension.PrincipalConstantExtension
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.PicardDegree
public import Nyll.AlgebraicCurves.FunctionFields.Constants.DerivationConstantExtensionMapMem
public import Nyll.AlgebraicCurves.Places.Orders.OrdNegTranscendental
public import Nyll.AlgebraicCurves.Places.Differentials.MulDiffCoeffDDivMemEvalAtEqIntCastOrd
public import Nyll.AlgebraicCurves.Differentials.Kaehler.KaehlerRankOneTranscendental

/-! # Torsion descent by logarithmic congruences -/

@[expose] public section

namespace AlgebraicCurve.ConstantDescent

open KaehlerDifferential
open AlgebraicCurves.Places.Proofs
open Place_mul_diffCoeff_D_div_mem_and_evalAt_eq_intCast_ord.AlgebraicCurve.Place
  (mul_derivation_mul_div_mul mul_derivation_zpow_div_zpow)

/-- The differentials of a transcendence basis are coordinates in characteristic zero. -/
private theorem coordinates {k L I : Type*} [Field k] [Field L] [Algebra k L] [CharZero k]
    {b : I → L} (basis : IsTranscendenceBasis k b) :
    ∃ e : Module.Basis I L Ω[L⁄k], ∀ i, e i = D k L (b i) := by
  classical
  let P := MvPolynomial I k
  let E := IntermediateField.adjoin k (Set.range b)
  let iso := basis.1.aevalEquivField
  let : Algebra P L := (MvPolynomial.aeval b).toRingHom.toAlgebra
  let : Algebra P E :=
    (iso.toAlgHom.toRingHom.comp (algebraMap P (FractionRing P))).toAlgebra
  have : IsScalarTower k P L := IsScalarTower.of_algebraMap_eq fun a =>
    ((MvPolynomial.aeval b).commutes a).symm
  have : IsScalarTower P E L := IsScalarTower.of_algebraMap_eq fun p =>
    (basis.1.aevalEquivField_algebraMap_apply_coe p).symm
  have : IsFractionRing P E := IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors P)
    (AlgEquiv.ofCommutes (e := iso.toRingEquiv) (fun _ => rfl) : FractionRing P ≃ₐ[P] E)
  have : Algebra.FormallyEtale P E :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := E) (nonZeroDivisors P)
  have : Algebra.IsAlgebraic E L := basis.isAlgebraic_field
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have : Algebra.FormallyEtale E L := Algebra.FormallyEtale.of_isSeparable _ _
  have : Algebra.FormallyEtale P L := Algebra.FormallyEtale.comp P E L
  refine ⟨((mvPolynomialBasis k I).baseChange L).map
    (tensorKaehlerEquivOfFormallyEtale k P L), fun i => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, mvPolynomialBasis_apply,
    tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, one_smul, map_D]
  exact congrArg (D k L) (MvPolynomial.aeval_X b i)

private theorem coordinate_derivation {k L : Type*} [Field k] [Field L] [Algebra k L]
    [CharZero k] {t : L} (ht : Transcendental k t) : ∃ δ : Derivation k L L, δ t = 1 := by
  classical
  have start : AlgebraicIndepOn k id ({t} : Set L) :=
    (algebraicIndependent_singleton_iff (R := k) (x := fun i : ({t} : Set L) => i.val)
      ⟨t, rfl⟩).mpr ht
  obtain ⟨S, contain, basis⟩ := exists_isTranscendenceBasis_superset start
  let i : S := ⟨t, contain (Set.mem_singleton t)⟩
  obtain ⟨e, value⟩ := coordinates basis
  refine ⟨(e.coord i).compDer (D k L), ?_⟩
  have eq : e i = D k L t := value i
  change e.coord i (D k L t) = 1
  rw [← eq, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

section Local

variable {k E L : Type*} [Field k] [Field E] [Field L] [Algebra k L] [Algebra E L]
    (w : Place E L) (δ : Derivation k L L)
    (stable : ∀ z ∈ w.toValuationSubring, δ z ∈ w.toValuationSubring)

include stable in
private theorem log_unit {x : L} (zero : w.ord x = 0) :
    δ x / x ∈ w.toValuationSubring := by
  rw [div_eq_mul_inv]
  refine mul_mem (stable x (w.integral_iff_order.mpr zero.ge)) (w.integral_iff_order.mpr ?_)
  rw [w.ord_inv, zero, neg_zero]

include stable in
/-- Logarithmic derivatives modulo regular functions are proportional to order. -/
private theorem log_relation {x y : L} (nx : x ≠ 0) (ny : y ≠ 0) :
    (w.ord y : L) * (δ x / x) - (w.ord x : L) * (δ y / y) ∈ w.toValuationSubring := by
  have balance : w.ord (x ^ w.ord y * y ^ (-w.ord x)) = 0 := by
    rw [w.ord_mul (zpow_ne_zero _ nx) (zpow_ne_zero _ ny), w.ord_zpow, w.ord_zpow]
    ring
  have regular := log_unit w δ stable balance
  rw [← one_mul (δ (x ^ w.ord y * y ^ (-w.ord x))), mul_derivation_mul_div_mul δ 1
    (zpow_ne_zero _ nx) (zpow_ne_zero _ ny), mul_derivation_zpow_div_zpow δ 1 nx,
    mul_derivation_zpow_div_zpow δ 1 ny, one_mul, one_mul, Int.cast_neg, neg_mul,
    ← sub_eq_add_neg] at regular
  exact regular

include stable in
private theorem simple_pole {x : L} (nx : x ≠ 0) (nonzero : δ x / x ≠ 0) :
    -1 ≤ w.ord (δ x / x) := by
  obtain ⟨π, one⟩ := w.exists_ord_eq_one
  have nz : π ≠ 0 := by
    intro eq
    rw [eq, w.ord_zero] at one
    exact zero_ne_one one
  have diff := log_relation w δ stable nx nz
  rw [one, Int.cast_one, one_mul] at diff
  have slope : π * (δ x / x) ∈ w.toValuationSubring := by
    have coefficient : (w.ord x : L) ∈ w.toValuationSubring := by
      simpa only [map_intCast] using w.algebraMap_mem' (w.ord x : E)
    have hπ : π ∈ w.toValuationSubring := w.integral_iff_order.mpr (by rw [one]; decide)
    have term := mul_mem coefficient (stable π hπ)
    have product := mul_mem hπ diff
    rw [mul_sub, mul_left_comm π, mul_comm π (δ π / π), div_mul_cancel₀ _ nz] at product
    simpa only [sub_add_cancel] using add_mem product term
  have bound := w.ord_nonneg_of_mem slope
  rw [w.ord_mul nz nonzero, one] at bound
  omega

include stable in
private theorem log_obstruction [CharZero L] {x z : L} (nx : x ≠ 0)
    (order : w.ord x ≠ 0) (regular : δ x / x ∈ w.toValuationSubring)
    (positive : 0 < w.ord z) (dz : δ z = -1) : False := by
  have nz : z ≠ 0 := fun e => (lt_irrefl (0 : ℤ)) (by simpa only [e, w.ord_zero] using positive)
  have term : (w.ord z : L) * (δ x / x) ∈ w.toValuationSubring := by
    simpa only [map_intCast] using mul_mem (w.algebraMap_mem' (w.ord z : E)) regular
  have second := sub_mem term (log_relation w δ stable nx nz)
  rw [sub_sub_cancel, dz, div_eq_mul_inv] at second
  have nonzero : (w.ord x : L) ≠ 0 := Int.cast_ne_zero.mpr order
  have val := w.ord_nonneg_of_mem second
  have constant (m : ℤ) : w.ord (m : L) = 0 := by
    simpa only [map_intCast] using w.ord_algebraMap (m : E)
  rw [w.ord_mul nonzero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) (inv_ne_zero nz)),
    w.ord_mul (neg_ne_zero.mpr one_ne_zero) (inv_ne_zero nz), constant,
    show w.ord (-1) = 0 by simpa only [Int.cast_neg, Int.cast_one] using constant (-1),
    w.ord_inv] at val
  omega

end Local

end AlgebraicCurve.ConstantDescent

namespace AlgebraicCurve.Divisor

open ConstantDescent

theorem exists_torsion_descent_of_constantFieldExtension
    (K F K' F' : Type*) [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
    [Algebra K K'] [Algebra F F'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']
    [IsAlgClosed K] [CharZero K] [IsAlgClosed K']
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F)
    (hfg' : ∃ x : F', Transcendental K' x ∧
      FiniteDimensional (IntermediateField.adjoin K' ({x} : Set F')) F')
    [IsCurveOver K F] [IsCurveOver K' F']
    (hgen : IntermediateField.adjoin K' (Set.range (algebraMap F F')) = ⊤)
    (n : ℕ) (hn : n ≠ 0) (D' : Divisor K' F')
    (hD' : ∃ g' : F', g' ≠ 0 ∧ ∀ v' : Place K' F', (n : ℤ) * D' v' = v'.ord g') :
    ∃ (D : Divisor K F) (h' : F'), h' ≠ 0 ∧
      (∃ g : F, g ≠ 0 ∧ ∀ v : Place K F, (n : ℤ) * D v = v.ord g) ∧
      (∀ (v : Place K F) (v' : Place K' F'),
        v'.toValuationSubring.comap (algebraMap F F') = v.toValuationSubring →
          D' v' = D v + v'.ord h') ∧
      (∀ v' : Place K' F',
        (∀ v : Place K F, v'.toValuationSubring.comap (algebraMap F F') ≠ v.toValuationSubring) →
          D' v' = v'.ord h') := by
  classical
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap K K').injective
  have : CharZero F' := charZero_of_injective_algebraMap (algebraMap K' F').injective
  choose r liesOver orders unique using
    Place.exists_comap_algebraMap_eq_of_constantFieldExtension K F K' F' hfg hfg' hgen
  have inj : Function.Injective r := by
    intro p q eq
    exact Place.ext ((liesOver p).symm.trans (by rw [eq, liesOver]))
  obtain ⟨g, ng, principal⟩ := hD'
  have multiple : (n : ℤ) • D' = divOf g := by
    apply Finsupp.ext
    intro w
    rw [_root_.smul_apply, smul_eq_mul, principal, divOf_coeff]
  have degreeZero : D'.degree = 0 := by
    have h := congrArg degree multiple
    rw [degree_divOf, map_zsmul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (Int.natCast_ne_zero.mpr hn)
  obtain ⟨x, hx, fin⟩ := id hfg
  obtain ⟨p, -⟩ := Place.exists_ord_neg_of_transcendental x hx
  obtain ⟨t, ht, finite⟩ := id hfg'
  obtain ⟨m, u, nu, sectionU, line⟩ := exists_reduced t ht D' degreeZero (r p)
  let B := D' + divOf u
  let A := D' + (m : ℤ) • Finsupp.single (r p) 1 + divOf u
  have eff : 0 ≤ A := divOf_add_mem_lSpace nu sectionU
  let z := g * u ^ n
  have nz : z ≠ 0 := mul_ne_zero ng (pow_ne_zero _ nu)
  have relation : (n : ℤ) • B = divOf z := by
    unfold B z
    rw [divOf_mul ng (pow_ne_zero _ nu), divOf_pow, smul_add, multiple]
  have generic (w : Place K' F') (hw : IsGeneric K F w) : A w = B w := by
    have ne : w ≠ r p := fun eq => hw p (by rw [eq]; exact liesOver p)
    simp only [A, B, add_apply, _root_.smul_apply, Finsupp.single_eq_of_ne ne,
      smul_zero, add_zero]
  have coeff (w : Place K' F') : (n : ℤ) * B w = w.ord z := by
    simpa only [_root_.smul_apply, smul_eq_mul, divOf_coeff] using DFunLike.congr_fun relation w
  have log_constant (δ : Derivation K F' F') (fixed : ∀ a : F, δ (algebraMap F F' a) = 0)
      (stable : ∀ w : Place K' F', ∀ b ∈ w.toValuationSubring, δ b ∈ w.toValuationSubring) :
      ∃ c : K', algebraMap K' F' c = δ z / z := by
    have bounded : δ z / z ∈ LSpace A := by
      apply mem_lSpace_iff_ord.mpr
      by_cases zero : δ z / z = 0
      · exact .inl zero
      refine .inr fun w => ?_
      have nonneg : 0 ≤ A w := eff w
      by_cases large : 1 ≤ A w
      · exact (neg_le_neg large).trans (simple_pole w δ (stable w) nz zero)
      have vanish : A w = 0 := by omega
      rw [vanish, neg_zero]
      apply w.ord_nonneg_of_mem
      by_cases newPoint : IsGeneric K F w
      · apply log_unit w δ (stable w)
        rw [← coeff, ← generic w newPoint, vanish, mul_zero]
      obtain ⟨v, lies⟩ := not_forall.mp newPoint
      obtain ⟨π, one⟩ := v.exists_ord_eq_one
      have up : w.ord (algebraMap F F' π) = 1 := by
        rw [unique v w (not_not.mp lies), orders, one]
      have nπ : algebraMap F F' π ≠ 0 := by
        intro e
        rw [e, w.ord_zero] at up
        exact zero_ne_one up
      have diff := log_relation w δ (stable w) nz nπ
      rwa [up, Int.cast_one, one_mul, fixed, zero_div, mul_zero, sub_zero] at diff
    obtain ⟨c, hc⟩ := line _ ((mem_lSpace_add_divOf_iff nu).mp bounded)
    exact ⟨c, mul_right_cancel₀ nu (by rw [← Algebra.smul_def, hc])⟩
  have away (w : Place K' F') (hw : IsGeneric K F w) : B w = 0 := by
    by_contra nonzero
    have order : w.ord z ≠ 0 := (coeff w) ▸ mul_ne_zero (Int.natCast_ne_zero.mpr hn) nonzero
    obtain ⟨a, ha⟩ := hw.exists_inMax_sub x
    obtain ⟨d, da⟩ := coordinate_derivation (transcendental_of_not_mem_range
      (hw.not_mem_range x hx ha))
    obtain ⟨δ, fixed, extend, stable⟩ :=
      exists_derivation_constantFieldExtension_map_mem K F K' F' hfg hfg' hgen d
    obtain ⟨c, hc⟩ := log_constant δ fixed stable
    have regular : δ z / z ∈ w.toValuationSubring := hc ▸ w.algebraMap_mem' c
    have derivative : δ (algebraMap F F' x - algebraMap K' F' a) = -1 := by
      rw [map_sub, fixed, extend, da, map_one, zero_sub]
    rcases ha with eq | positive
    · rw [eq, map_zero] at derivative
      exact (neg_ne_zero.mpr one_ne_zero) derivative.symm
    exact log_obstruction w δ (stable w) nz order regular positive derivative
  let D : Divisor K F := Finsupp.comapDomain r B inj.injOn
  have read (v : Place K F) : D v = B (r v) := by
    unfold D
    rw [Finsupp.comapDomain_apply]
  have down : IsPrincipal ((n : ℤ) • D) := by
    refine isPrincipal_of_constantFieldExtension K F K' F' hfg hfg' hgen _ ((n : ℤ) • B)
      ?_ ?_ (isPrincipal_iff_eq_divOf.mpr ⟨z, nz, relation⟩)
    · intro w v hw
      rw [_root_.smul_apply, _root_.smul_apply, read, unique v w hw]
    · intro w hw
      rw [_root_.smul_apply, away w hw, smul_zero]
  obtain ⟨b, nb, value⟩ := down
  have recover (w : Place K' F') : D' w = B w + w.ord u⁻¹ := by
    simp only [B, add_apply, divOf_coeff, w.ord_inv, add_neg_cancel_right]
  refine ⟨D, u⁻¹, inv_ne_zero nu, ⟨b, nb, fun v => ?_⟩, ?_, ?_⟩
  · simpa only [_root_.smul_apply, smul_eq_mul] using value v
  · intro v w hw
    rw [recover, read, unique v w hw]
  · intro w hw
    rw [recover, away w hw, zero_add]

end AlgebraicCurve.Divisor
