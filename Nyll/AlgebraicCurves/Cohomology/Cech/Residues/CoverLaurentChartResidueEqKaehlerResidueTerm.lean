/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.NormNum
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.LaurentChart
public import Nyll.AlgebraicCurves.Differentials.Residues.Basic
public import Nyll.AlgebraicCurves.Foundations.Polynomial.RingHomLaurentSeriesDerivativeEq
public import Nyll.AlgebraicCurves.Places.Differentials.AlgebraMapCoeffNegOneEqLocalResidueMulDifferentialCoeffD
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index

import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineOpenCoverKaehler

/-! # Residues in a Laurent coordinate

The change of parameter has the form X times a unit. Its Jacobian
is therefore a unit as well, so integral functions have integral
differential coefficients in the chosen local basis.
-/

public section

open AlgebraicCurve
open AlgebraicCurves.Places.Proofs.PlaceResidueCoefficient.ResFFProof

universe u v w

theorem TwoChartCech.Cover.LaurentChart.residue_eq_kaehlerResidueTerm {k : Type u} [Field k] {F :
  Type v} [Field F] [Algebra k F]
    [AlgebraicCurve.HasCanonicalLocalResidueKStar k F]
    {𝒰 : TwoChartCech.Cover.{u, w} k} (Λ : 𝒰.LaurentChart) (ψ : 𝒰.A01 →ₐ[k] F)
    (Φ : Ω[𝒰.A01⁄k] →ₗ[k] Ω[F⁄k])
    (hΦ : ∀ s g : 𝒰.A01, Φ (s • KaehlerDifferential.D k 𝒰.A01 g) = ψ s • KaehlerDifferential.D k
      F (ψ g))
    (Λ' : F →+* LaurentSeries k) (hΛ' : ∀ y : 𝒰.A01, Λ' (ψ y) = Λ.expand y)
    (v : AlgebraicCurve.Place k F) [v.DCoordGenerates] [Nontrivial Ω[F⁄k]]
    (hΛv : ∀ f : F, f ∈ v.toValuationSubring ↔ Λ' f ∈ (HahnSeries.ofPowerSeries ℤ k).range)
    {t₀ : F} (ht₀ : Λ' t₀ = HahnSeries.single 1 1) (η : Ω[𝒰.A01⁄k]) :
    Λ.residue η = AlgebraicCurve.kaehlerResidueTerm (Φ η) (AlgebraicCurve.diagonalHom k F 1) v := by
  have const (a : k) : Λ' (algebraMap k F a) = HahnSeries.C a := by
    rw [show algebraMap k F a = ψ (algebraMap k 𝒰.A01 a) from (ψ.commutes a).symm, hΛ',
      Λ.expand_algebraMap]
  have unitTerm {x z : F} (hz : z ∈ v.toValuationSubring) (inv : x * z = 1)
      {p : PowerSeries k} (hp : HahnSeries.ofPowerSeries ℤ k p = Λ' x) :
      PowerSeries.constantCoeff p ≠ 0 := by
    obtain ⟨q, hq⟩ := (hΛv z).mp hz
    have prod : p * q = 1 := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      rw [map_mul, hp, hq, ← map_mul, inv, map_one, map_one]
    exact isUnit_iff_ne_zero.mp (PowerSeries.isUnit_iff_constantCoeff.mp
      (isUnit_iff_exists_inv.mpr ⟨q, prod⟩))
  have onto : Function.Surjective (algebraMap k v.ResidueField) := by
    intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨p, hp⟩ := (hΛv x).mp x.property
    let c := PowerSeries.constantCoeff p
    let y := x - algebraMap k v.toValuationSubring c
    have expand : HahnSeries.ofPowerSeries ℤ k (p - PowerSeries.C c) = Λ' y := by
      unfold y
      rw [show (↑(x - algebraMap k v.toValuationSubring c) : F) =
        (x : F) - ↑(algebraMap k v.toValuationSubring c) from rfl, Place.coe_algebraMap, map_sub,
          HahnSeries.ofPowerSeries_C,
        hp, map_sub, const]
    refine ⟨c, ?_⟩
    change IsLocalRing.residue _ (algebraMap k v.toValuationSubring c) = IsLocalRing.residue _ x
    rw [eq_comm, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro unit
    obtain ⟨z, hz⟩ := unit.exists_right_inv
    have prod : (y : F) * z = 1 := congrArg (fun a : v.toValuationSubring => (a : F)) hz
    exact unitTerm z.property prod expand (by unfold c; rw [map_sub, PowerSeries.constantCoeff_C,
      sub_self])
  have trace (a : k) : Algebra.trace k v.ResidueField (algebraMap k _ a) = a := by
    let e := AlgEquiv.ofBijective (Algebra.ofId k v.ResidueField)
      ⟨(algebraMap k v.ResidueField).injective, onto⟩
    rw [Algebra.trace_algebraMap, ← e.toLinearEquiv.finrank_eq, Module.finrank_self, one_smul]
  obtain ⟨chain, nonzero⟩ :=
    RingHom.laurentSeries_derivative_eq_of_kaehlerDifferential_D_eq_smul Λ' const ht₀
  let A := v.differentialCoeff (KaehlerDifferential.D k F t₀)
  have nz : A ≠ 0 := v.differentialCoeff_ne_zero (nonzero inferInstance)
  let slope := fun x : F => v.differentialCoeff (KaehlerDifferential.D k F x) / A
  have product (x : F) : slope x * A = v.differentialCoeff (KaehlerDifferential.D k F x) :=
    div_mul_cancel₀ _ nz
  have deriv (x : F) : LaurentSeries.derivative k (Λ' x) = Λ' (slope x) := by
    apply chain
    calc
      _ = (slope x * A) • v.dCoord := by rw [product, v.differentialCoeff_smul_dCoord]
      _ = _ := by rw [mul_smul, show A • v.dCoord = _ from
        v.differentialCoeff_smul_dCoord (KaehlerDifferential.D k F t₀)]
  have integral : A ∈ v.toValuationSubring := by
    obtain ⟨_, ht, order⟩ := ord_eq_one_of_chart v Λ' hΛv ht₀
    let y := v.uniformizer * t₀⁻¹
    have hy : y ≠ 0 := mul_ne_zero v.uniformizer_ne_zero (inv_ne_zero ht)
    have val : v.ord y = 0 := by
      unfold y
      rw [v.ord_mul v.uniformizer_ne_zero (inv_ne_zero ht), v.ord_inv, order,
        v.ord_uniformizer, add_neg_cancel]
    obtain ⟨q, hq⟩ := (hΛv y).mp (v.integral_iff_order.mpr val.ge)
    have hi : y⁻¹ ∈ v.toValuationSubring := v.integral_iff_order.mpr (by
      rw [v.ord_inv, val, neg_zero])
    have expand : Λ' v.uniformizer = HahnSeries.ofPowerSeries ℤ k (PowerSeries.X * q) := by
      rw [map_mul, HahnSeries.ofPowerSeries_X, hq, ← ht₀, ← map_mul]
      unfold y
      rw [mul_left_comm, mul_inv_cancel₀ ht, mul_one]
    have jac : PowerSeries.constantCoeff (PowerSeries.derivative (PowerSeries.X * q)) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative,
        PowerSeries.coeff_succ_X_mul, Nat.cast_zero, zero_add, mul_one,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact unitTerm hi (mul_inv_cancel₀ hy) hq
    have ratio : slope v.uniformizer = A⁻¹ := by
      change v.differentialCoeff v.dCoord / A = _
      rw [v.differentialCoeff_dCoord, one_div]
    have eq := deriv v.uniformizer
    rw [ratio, expand, LaurentSeries.derivative_ofPowerSeries] at eq
    have mem := inv_mem_range_ofPowerSeries jac
    rw [eq, ← map_inv₀, inv_inv] at mem
    exact (hΛv A).mpr mem
  have regular (x : F) (hx : x ∈ v.toValuationSubring) :
      v.differentialCoeff (KaehlerDifferential.D k F x) ∈ v.toValuationSubring := by
    obtain ⟨p, hp⟩ := (hΛv x).mp hx
    rw [← product]
    refine mul_mem ((hΛv _).mpr ⟨PowerSeries.derivative p, ?_⟩) integral
    rw [← deriv, ← hp, LaurentSeries.derivative_ofPowerSeries]
  have compare := fun x : F =>
    v.algebraMap_coeff_neg_one_eq_localResidue_mul_differentialCoeff_D
      onto regular Λ' const hΛv ht₀ x
  induction η using KaehlerDifferential.monomial_induction with
  | basic s g =>
    rw [Λ.residue_smul_D, hΦ, kaehlerResidueTerm, diagonalHom_apply, one_mul,
      v.differentialCoeff_smul, ← product (ψ g), ← mul_assoc, ← compare, trace,
      map_mul, hΛ', ← deriv, hΛ']
  | zero => simp only [map_zero, kaehlerResidueTerm, v.differentialCoeff_zero, mul_zero]
  | sum x y hx hy =>
    rw [map_add, map_add, hx, hy]
    simp only [kaehlerResidueTerm, v.differentialCoeff_add, mul_add, map_add]
