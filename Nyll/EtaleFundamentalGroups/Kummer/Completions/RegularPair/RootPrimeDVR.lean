/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.LocalGeometry.HeightOne.PrincipalDVR
import StacksFrontier.RingTheory.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Nyll.EtaleFundamentalGroups.Kummer.LocalGeometry.Regular.PairPrimeDichotomy
public import Nyll.EtaleFundamentalGroups.Kummer.SelectedRoot.Prime.StandardCompletion

/-!
# The retained root divisor over a completed regular pair is a DVR

Stacks supplies Noetherianity of the maximal-adic completion, so the
root divisor is treated by the general Noetherian comparison. For the
separate case of an arbitrary separated local domain we also derive
the DVR property of a principal prime localization from separatedness.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

open IsLocalRing
open Polynomial
open RingTheory.Sequence

universe u

/-- In a maximal-adically separated local domain, a principal prime has no
nonzero prime strictly below it.  Repeated divisibility by its generator
would otherwise put a fixed nonzero element in every power of the maximal
ideal. -/
private theorem prime_eq_span_of_nonzero_le_span_of_isHausdorff
    {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R]
    [IsHausdorff (maximalIdeal R) R]
    {x : R} (hx : Prime x)
    (P : Ideal R) [P.IsPrime]
    (hPne : P ≠ ⊥) (hPle : P ≤ Ideal.span ({x} : Set R)) :
    P = Ideal.span ({x} : Set R) := by
  apply le_antisymm hPle
  rw [Ideal.span_le, Set.singleton_subset_iff]
  by_contra hxP
  obtain ⟨a, haP, haNe⟩ : ∃ a : R, a ∈ P ∧ a ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hPne
    rw [eq_bot_iff]
    intro a ha
    exact hall a ha
  have hfactor : ∀ n : ℕ, ∃ b : R, b ∈ P ∧ a = x ^ n * b := by
    intro n
    induction n with
    | zero =>
        exact ⟨a, haP, by rw [pow_zero, one_mul]⟩
    | succ n ih =>
        obtain ⟨b, hbP, hab⟩ := ih
        have hbSpan : b ∈ Ideal.span ({x} : Set R) := hPle hbP
        rw [Ideal.mem_span_singleton] at hbSpan
        obtain ⟨c, hc⟩ := hbSpan
        have hcP : c ∈ P := by
          apply ((inferInstance : P.IsPrime).mem_or_mem ?_).resolve_left hxP
          rw [← hc]
          exact hbP
        refine ⟨c, hcP, ?_⟩
        calc
          a = x ^ n * b := hab
          _ = x ^ n * (x * c) := by rw [hc]
          _ = x ^ (n + 1) * c := by rw [pow_succ, mul_assoc]
  have hxMax : x ∈ maximalIdeal R :=
    (mem_maximalIdeal x).mpr hx.not_isUnit
  have haPow : ∀ n : ℕ, a ∈ maximalIdeal R ^ n := by
    intro n
    obtain ⟨b, -, hab⟩ := hfactor n
    rw [hab]
    exact (maximalIdeal R ^ n).mul_mem_right b
      (Ideal.pow_mem_pow hxMax n)
  have haZero : a = 0 :=
    IsHausdorff.haus (I := maximalIdeal R) inferInstance a fun n ↦ by
      exact SModEq.zero.2 <| by
        simpa [Ideal.smul_top_eq_map] using haPow n
  exact haNe haZero

/-- The localization at a prime generator in a maximal-adically separated
local domain is a DVR, without a Noetherian hypothesis on the ring.

The only dimension input is generated internally: prime contraction for a
localization and the preceding separatedness lemma show that every nonzero
prime of the localization is maximal. -/
theorem exists_isDiscreteValuationRing_localizationAtPrime_of_prime_isHausdorff
    {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R]
    [IsHausdorff (maximalIdeal R) R]
    {x : R} (hx : Prime x) :
    let q := Ideal.span ({x} : Set R)
    letI : q.IsPrime := Ideal.isPrime_span_singleton_of_prime hx
    let V := Localization.AtPrime q
    ∃ hdomain : IsDomain V,
      letI : IsDomain V := hdomain
      IsDiscreteValuationRing V := by
  dsimp only
  let q := Ideal.span ({x} : Set R)
  let : q.IsPrime := Ideal.isPrime_span_singleton_of_prime hx
  let V := Localization.AtPrime q
  have hdomain : IsDomain V :=
    IsLocalization.isDomain_of_le_nonZeroDivisors
      V q.primeCompl_le_nonZeroDivisors
  let : IsDomain V := hdomain
  have hdim : Ring.KrullDimLE 1 V := by
    apply Ring.KrullDimLE.mk₁'
    intro P hPne hPPrime
    let : P.IsPrime := hPPrime
    let p : Ideal R := P.under R
    let : p.IsPrime := hPPrime.comap (algebraMap R V)
    have hpNe : p ≠ ⊥ := by
      exact ne_of_gt <|
        IsLocalization.bot_lt_under_prime
          (M := q.primeCompl) (S := V)
          q.primeCompl_le_nonZeroDivisors P hPne
    have hpLe : p ≤ q := by
      intro r hr
      by_contra hrq
      have hrUnit : IsUnit (algebraMap R V r) :=
        IsLocalization.map_units V (⟨r, hrq⟩ : q.primeCompl)
      have hrP : algebraMap R V r ∈ P := hr
      exact hPPrime.ne_top (P.eq_top_of_isUnit_mem hrP hrUnit)
    have hpEq : p = q :=
      prime_eq_span_of_nonzero_le_span_of_isHausdorff
        hx p hpNe hpLe
    have hPMap : p.map (algebraMap R V) = P :=
      IsLocalization.map_under q.primeCompl V P
    have hPEq : P = maximalIdeal V := by
      calc
        P = p.map (algebraMap R V) := hPMap.symm
        _ = q.map (algebraMap R V) := by rw [hpEq]
        _ = maximalIdeal V :=
          IsLocalization.AtPrime.map_eq_maximalIdeal q V
    rw [hPEq]
    exact maximalIdeal.isMaximal V
  let : Ring.KrullDimLE 1 V := hdim
  have hqNe : q ≠ ⊥ := by
    intro hq
    have hxZero : x = 0 := by
      have : x ∈ q := Ideal.mem_span_singleton_self x
      rw [hq, Ideal.mem_bot] at this
      exact this
    exact hx.ne_zero hxZero
  have hnotField : ¬ IsField V :=
    IsLocalization.AtPrime.not_isField R hqNe V
  have hmaxV :
      maximalIdeal V =
        Ideal.span ({algebraMap R V x} : Set V) := by
    calc
      maximalIdeal V = q.map (algebraMap R V) :=
        (IsLocalization.AtPrime.map_eq_maximalIdeal q V).symm
      _ = Ideal.span ({algebraMap R V x} : Set V) := by
        simp only [q, Ideal.map_span, Set.image_singleton]
  have hprincipal : (maximalIdeal V).IsPrincipal := by
    refine ⟨algebraMap R V x, ?_⟩
    simpa using hmaxV
  exact ⟨hdomain,
    isDiscreteValuationRing_of_krullDimLE_one_of_maximalIdeal_isPrincipal
      hnotField hprincipal⟩

/-- A prime parameter of a completed regular pair gives a DVR at its
root divisor. -/
theorem
    exists_maximalAdicCompletion_regularPair_oneRootPrime_localDVR
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {x z : R}
    (hreg : IsRegular R [x, z])
    (hgen : Ideal.ofList [x, z] = maximalIdeal R)
    {N : ℕ} (hN : 0 < N) :
    let Rhat := AdicCompletion (maximalIdeal R) R
    let xhat : Rhat := algebraMap R Rhat x
    let Dhat := AdjoinRoot (X ^ N - C xhat)
    let qhat := Ideal.span
      ({AdjoinRoot.root (X ^ N - C xhat)} : Set Dhat)
    letI : IsDomain Rhat :=
      (maximalAdicCompletion_regularPair_geometry hreg hgen).1
    letI : qhat.IsPrime := Ideal.isPrime_span_singleton_of_prime
      (prime_adjoinRoot_root_of_prime hN
        (maximalAdicCompletion_regularPair_geometry hreg hgen).2.2.2.1)
    ∃ hdomain : IsDomain (Localization.AtPrime qhat),
      letI : IsDomain (Localization.AtPrime qhat) := hdomain
      IsDiscreteValuationRing (Localization.AtPrime qhat) := by
  dsimp only
  let Rhat := AdicCompletion (maximalIdeal R) R
  let xhat : Rhat := algebraMap R Rhat x
  have hgeometry := maximalAdicCompletion_regularPair_geometry hreg hgen
  let : IsDomain Rhat := hgeometry.1
  have : IsNoetherianRing Rhat := AdicCompletion.isNoetherianRing (maximalIdeal R)
  have hxhat : Prime xhat := hgeometry.2.2.2.1
  exact adjoinRootLocalizationAtRootPrime_dvr hN hxhat

end EtaleFundamentalGroups.Kummer

end
