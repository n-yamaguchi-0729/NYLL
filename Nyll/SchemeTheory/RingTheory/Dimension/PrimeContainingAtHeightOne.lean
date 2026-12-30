/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Dimension.PuncturedHypersurfacePrime
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Tactic.Push
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityBranchLocus.Basic

/-!
# Height-one primes containing an element of a local ring

This file uses Stacks Project Tag 0BJG for the existence of a height-one
prime containing a given element of the maximal ideal. It also relates
strict prime chains to the dimension of the associated quotients.
-/

@[expose] public section

open IsLocalRing

namespace SchemeTheory

universe u

/-- A strict prime chain below the maximal ideal gives quotient dimension at
least two. The primes need not be minimal, and Noetherianity is unnecessary. -/
theorem two_le_quotient_dimension_of_prime_chain
    {R : Type u} [CommRing R] [IsLocalRing R]
    (P Q : Ideal R) [P.IsPrime] [Q.IsPrime]
    (hPQ : P < Q) (hQm : Q < maximalIdeal R) :
    (2 : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ P) := by
  let q : R →+* R ⧸ P := Ideal.Quotient.mk P
  have : IsLocalRing (R ⧸ P) := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  have hker : RingHom.ker q ≤ Q := by
    rw [Ideal.mk_ker]
    exact hPQ.le
  let Q' := Q.map q
  have : Q'.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker
  have hcomap : Q'.comap q = Q := by
    rw [Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hPQ.le]
  have hQ'bot : (⊥ : Ideal (R ⧸ P)) < Q' := by
    apply lt_of_le_of_ne bot_le
    intro h
    have hQP : Q = P := by
      rw [← hcomap, ← h, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
    exact hPQ.ne hQP.symm
  have hQ'm : Q' < maximalIdeal (R ⧸ P) := by
    apply lt_of_le_of_ne (IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance))
    intro h
    have hQm' : Q = maximalIdeal R := by
      rw [← hcomap, h, maximalIdeal_comap q]
    exact hQm.ne hQm'
  have hOne : (1 : ℕ∞) ≤ Q'.height := by
    have h := Ideal.height_add_one_le_of_lt_of_isPrime hQ'bot
    exact (le_add_self : (1 : ℕ∞) ≤ (⊥ : Ideal (R ⧸ P)).height + 1).trans h
  have hTwo : (2 : ℕ∞) ≤ (maximalIdeal (R ⧸ P)).height := by
    calc
      (2 : ℕ∞) = 1 + 1 := rfl
      _ ≤ Q'.height + 1 := add_le_add hOne le_rfl
      _ ≤ (maximalIdeal (R ⧸ P)).height := Ideal.height_add_one_le_of_lt_of_isPrime hQ'm
  rw [← maximalIdeal_height_eq_ringKrullDim]
  exact WithBot.coe_le_coe.mpr hTwo

/-- Every element of the maximal ideal of a positive-dimensional Noetherian
local ring lies in a height-one prime. -/
theorem exists_height_one_prime_containing
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (hdim : (1 : WithBot ℕ∞) ≤ ringKrullDim R)
    (f : R) (hf : f ∈ maximalIdeal R) :
    ∃ P : Ideal R, P.IsPrime ∧ f ∈ P ∧ P.height = 1 :=
  IsLocalRing.exists_isPrime_height_eq_one_of_mem_maximalIdeal R hdim f hf

/-- In a positive-dimensional Noetherian local ring, every element of the
maximal ideal lies in a prime whose localization has dimension one
(Stacks Project Tag 0BJG). -/
theorem exists_prime_containing_ringKrullDim_localization_eq_one
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (hdim : (1 : WithBot ℕ∞) ≤ ringKrullDim R)
    (f : R) (hf : f ∈ maximalIdeal R) :
    ∃ (P : Ideal R) (_ : P.IsPrime), f ∈ P ∧
      ringKrullDim (Localization.AtPrime P) = 1 := by
  obtain ⟨P, hP, hfP, hheight⟩ := exists_height_one_prime_containing R hdim f hf
  have : P.IsPrime := hP
  refine ⟨P, hP, hfP, ?_⟩
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height P (Localization.AtPrime P), hheight]
  rfl

end SchemeTheory
