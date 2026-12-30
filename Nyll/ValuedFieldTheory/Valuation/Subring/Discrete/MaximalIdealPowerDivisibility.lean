/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.Push
import Mathlib.Algebra.Order.Archimedean.Basic
import Nyll.ValuedFieldTheory.Valuation.Subring.Dimension.MulArchimedeanValueGroup

/-!
# Valuation Subring exists dvd pow of mem maximal Ideal
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Valuations.Proofs.ValuationSubring_exists_dvd_pow_of_mem_maximalIdeal

namespace Ws25
namespace Archimedean

section Archimedean

variable {K : Type*} [Field K]

variable (A : ValuationSubring K) {q : ℕ} [hq : Fact q.Prime]

local notation "w" => ValuationSubring.valuation A

private theorem exists_dvd_pow [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (hqA : (q : K) ∈ A.nonunits) (c : A) (hc : c ≠ 0)
    (c' : A) (hc' : c' ∈ IsLocalRing.maximalIdeal A) (hc'0 : c' ≠ 0) :
    ∃ M : ℕ, c ∣ c' ^ M := by
  have : MulArchimedean A.ValueGroup :=
    A.mulArchimedean_valueGroup_of_isAlgebraic_of_valuation_natCast_lt_one
      hq.out (A.mem_nonunits_iff.mp hqA)
  let x : A.ValueGroupˣ := Units.mk0 (w c)
    ((Valuation.ne_zero_iff w).mpr fun h ↦ hc (Subtype.ext h))
  let y : A.ValueGroupˣ := Units.mk0 (w c')
    ((Valuation.ne_zero_iff w).mpr fun h ↦ hc'0 (Subtype.ext h))
  have hy : y < 1 := (A.valuation_lt_one_iff c').mp hc'
  obtain ⟨M, hM⟩ := exists_pow_lt hy x
  have hval : w ((c' : K) ^ M) ≤ w c := by
    rw [map_pow]
    exact hM.le
  obtain ⟨a, ha⟩ := (A.valuation_le_iff ((c' : K) ^ M) c).mp hval
  exact ⟨M, a, Subtype.ext (ha.symm.trans (mul_comm _ _))⟩

/-- A nonzero element of the maximal ideal has a power divisible by any nonzero element. -/
theorem exists_pow_eq_mul_of_mem_maximalIdeal [CharZero K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (hqA : (q : K) ∈ A.nonunits) (c : A) (hc0 : c ≠ 0) (c' : A)
    (hc' : c' ∈ IsLocalRing.maximalIdeal A) (hc'0 : c' ≠ 0) :
    ∃ M : ℕ, ∃ a : A, (c' : K) ^ M = c * a := by
  obtain ⟨M, a, ha⟩ := exists_dvd_pow A hqA c hc0 c' hc' hc'0
  exact ⟨M, a, congrArg (fun b : A ↦ (b : K)) ha⟩

/-- A map to a field of the given residue characteristic kills the maximal ideal. -/
theorem map_eq_zero_of_mem_maximalIdeal [CharZero K] [Algebra ℚ K] [Algebra.IsAlgebraic ℚ K]
    (hqA : (q : K) ∈ A.nonunits) {k : Type*} [Field k] [CharP k q] (red : A →+* k)
    (a : A) (ha : a ∈ IsLocalRing.maximalIdeal A) : red a = 0 := by
  by_cases ha0 : a = 0
  · rw [ha0, map_zero]
  have hq0 : (q : A) ≠ 0 := Nat.cast_ne_zero.mpr hq.out.ne_zero
  obtain ⟨M, hM⟩ := exists_dvd_pow A hqA (q : A) hq0 a ha ha0
  have hqker : (q : A) ∈ RingHom.ker red := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  exact RingHom.mem_ker.mp
    ((RingHom.ker_isPrime red).mem_of_pow_mem M ((RingHom.ker red).mem_of_dvd hM hqker))

/-- Power divisibility in a valuation ring on the algebraic closure of the rationals. -/
theorem exists_pow_eq_mul_of_mem_maximalIdeal_algebraicClosure
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hqA : (q : AlgebraicClosure ℚ) ∈ A.nonunits)
    (c : A) (hc0 : c ≠ 0) (c' : A) (hc' : c' ∈ IsLocalRing.maximalIdeal A) (hc'0 : c' ≠ 0) :
    ∃ M : ℕ, ∃ a : A, (c' : AlgebraicClosure ℚ) ^ M = c * a :=
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  exists_pow_eq_mul_of_mem_maximalIdeal A hqA c hc0 c' hc' hc'0

/-- The corresponding maximal ideal is killed under reduction to the residue characteristic. -/
theorem map_eq_zero_of_mem_maximalIdeal_algebraicClosure
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hqA : (q : AlgebraicClosure ℚ) ∈ A.nonunits)
    {k : Type*} [Field k] [CharP k q] (red : A →+* k)
    (a : A) (ha : a ∈ IsLocalRing.maximalIdeal A) : red a = 0 :=
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  map_eq_zero_of_mem_maximalIdeal A hqA red a ha

end Archimedean

end Ws25.Archimedean

/-- Some power of a nonzero element of the maximal ideal is divisible by any nonzero element. -/
theorem _root_.ValuationSubring.exists_dvd_pow_of_mem_maximalIdeal
    (A : ValuationSubring (AlgebraicClosure ℚ)) {q : ℕ} [Fact q.Prime]
    (hq : ((q : ℕ) : AlgebraicClosure ℚ) ∈ A.nonunits)
    (c : A) (hc : c ≠ 0) (c' : A) (hc' : c' ∈ IsLocalRing.maximalIdeal A) (hc'0 : c' ≠ 0) :
    ∃ M : ℕ, c ∣ c' ^ M := by
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  exact Ws25.Archimedean.exists_dvd_pow A hq c hc c' hc' hc'0
end AlgebraicCurves.Valuations.Proofs.ValuationSubring_exists_dvd_pow_of_mem_maximalIdeal
end ProofImplementation
