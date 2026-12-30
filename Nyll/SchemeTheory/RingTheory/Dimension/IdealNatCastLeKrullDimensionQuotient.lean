/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.Order.WithBot
public import Mathlib.Data.ENat.Basic
public import Nyll.SchemeTheory.RingTheory.Dimension.IdealHeightAddKrullDimensionQuotientEqKrullDimension
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.SetTheory.Cardinal.ENat
import Nyll.SchemeTheory.RingTheory.Dimension.AffineDomain
import StacksFrontier.RingTheory.Spectrum.Prime.LocalDimension

/-! # Lower bound for the dimension of every component of a closed fiber -/

public section

universe u v w

private theorem componentHeight {R : Type v} {C : Type w} [CommRing R] [CommRing C]
    [Algebra R C] [IsNoetherianRing R] [IsNoetherianRing C] (p : Ideal R) [p.IsMaximal]
    (Q : Ideal C) (hQ : Q ∈ (p.map (algebraMap R C)).minimalPrimes) :
    Q.height ≤ p.height := by
  let I : Ideal C := p.map (algebraMap R C)
  let π : C →+* C ⧸ I := Ideal.Quotient.mk I
  have h : I ≤ Q := hQ.1.2
  let : Q.IsPrime := hQ.1.1
  have below : p ≤ Q.under R := Ideal.map_le_iff_le_comap.mp h
  let : Q.LiesOver p := ⟨Ideal.IsMaximal.eq_of_le inferInstance
    (Ideal.IsPrime.ne_top inferInstance) below⟩
  have minimal : (Q.map π).height = 0 := by
    rw [Ideal.height_eq_zero_iff]
    have image : (Q.map π).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact h)
    refine ⟨⟨image, bot_le⟩, ?_⟩
    rintro J ⟨prime, _⟩ smaller
    apply Ideal.map_le_iff_le_comap.mpr
    refine hQ.2 ⟨Ideal.comap_isPrime J π, ?_⟩
      ((Ideal.comap_mono smaller).trans (Ideal.comap_map_mk h).le)
    have kernel : I = (⊥ : Ideal (C ⧸ I)).comap π := by
      rw [← RingHom.ker_eq_comap_bot]
      exact (Ideal.mk_ker (I := I)).symm
    exact kernel.le.trans (Ideal.comap_mono bot_le)
  calc
    Q.height ≤ p.height + (Q.map π).height := Ideal.height_le_height_add_of_liesOver p Q
    _ = p.height := by rw [minimal, add_zero]

/-- Algebraic independence gives a bound valid even without restricting to the open
set on which the chosen normalization is integral. -/
theorem Ideal.natCast_le_ringKrullDim_quotient_of_mem_minimalPrimes_map_of_algebraicIndependent
    (k : Type u) [Field k] {R : Type v} {C : Type w} [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] [CommRing C] [IsDomain C] [Algebra k C] [Algebra R C]
    [IsScalarTower k R C] [Algebra.FiniteType R C]
    {d : ℕ} (z : Fin d → C) (hz : AlgebraicIndependent R z) (r : R) (_hr : r ≠ 0)
    (_hint : ∀ c : C, ∃ n : ℕ, IsIntegral (Algebra.adjoin R (Set.range z)) (r ^ n • c))
    (p : Ideal R) [p.IsMaximal] (_hrp : r ∉ p)
    (Q : Ideal C) (hQ : Q ∈ (p.map (algebraMap R C)).minimalPrimes) :
    (d : WithBot ℕ∞) ≤ ringKrullDim (C ⧸ Q) := by
  let : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  let : Algebra.FiniteType k C := Algebra.FiniteType.trans (S := R) inferInstance inferInstance
  let : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  let : FaithfulSMul R C := (faithfulSMul_iff_algebraMap_injective R C).mpr hz.algebraMap_injective
  let : Q.IsPrime := hQ.1.1
  have independent : (d : ℕ∞) ≤ Cardinal.toENat (Algebra.trdeg R C) := by
    apply Cardinal.natCast_le_toENat.mpr
    simpa only [Cardinal.mk_fin, Cardinal.lift_natCast, Cardinal.lift_uzero] using
      hz.lift_cardinalMk_le_trdeg
  have tower := congrArg Cardinal.toENat (lift_trdeg_add_eq k R C)
  rw [map_add, Cardinal.toENat_lift, Cardinal.toENat_lift, Cardinal.toENat_lift] at tower
  have base : Q.height ≤ Cardinal.toENat (Algebra.trdeg k R) := by
    have bound := Ideal.height_le_ringKrullDim_of_ne_top
      (show p ≠ ⊤ from Ideal.IsPrime.ne_top inferInstance)
    rw [Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k R] at bound
    exact (componentHeight p Q hQ).trans (WithBot.coe_le_coe.mp bound)
  have formula :=
    Stacks.Spectrum.LocalDimensionFormula.ringKrullDim_eq_height_add_ringKrullDim_quotient k C Q
  rw [Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k C,
    Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k (C ⧸ Q), ← WithBot.coe_add,
    WithBot.coe_eq_coe] at formula
  rw [Algebra.ringKrullDim_eq_toENat_trdeg_of_finiteType k (C ⧸ Q), ← WithBot.coe_natCast,
    WithBot.coe_le_coe]
  apply (ENat.add_le_add_iff_left (Ideal.height_ne_top
    (show Q ≠ ⊤ from Ideal.IsPrime.ne_top inferInstance))).mp
  exact (add_le_add base independent).trans (tower.trans formula).le
