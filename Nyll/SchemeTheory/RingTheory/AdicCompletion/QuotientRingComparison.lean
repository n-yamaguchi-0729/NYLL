/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import StacksFrontier.RingTheory.AdicCompletion.PowSMulCompletion
import Mathlib.Algebra.Algebra.Equiv
import StacksFrontier.RingTheory.AdicCompletion.IteratedMvPolynomial

/-!
# The actual coefficient quotients of an adic completion

Evaluation identifies the quotient of the completed ring by the extended
ideal power with the original ideal-power quotient. The comparison is an
algebra equivalence over the original ring and retains literal evaluation.
In particular, every completed quotient coefficient has an original-ring
representative. No local-ring hypothesis is used.
-/

@[expose] public section

noncomputable section

namespace AdicCompletion

universe u

variable {R : Type u} [CommRing R] (I : Ideal R) (hI : I.FG)

/-- Evaluation gives the actual quotient-ring comparison, with its
original coefficient algebra structure. -/
def quotientPowAlgEquiv (n : ℕ) :
    (AdicCompletion I R ⧸ (I.map (algebraMap R (AdicCompletion I R))) ^ n) ≃ₐ[R]
      R ⧸ I ^ n :=
  (Ideal.quotientEquivAlgOfEq R (Ideal.map_pow (algebraMap R (AdicCompletion I R)) I n).symm).trans
    (quotMapPowAlgEquiv hI n)

/-- The class of an actual completed coefficient is its original evaluation. -/
theorem quotientPowAlgEquiv_mk (n : ℕ) (x : AdicCompletion I R) :
    quotientPowAlgEquiv I hI n (Ideal.Quotient.mk _ x) = evalₐ I n x := by
  rw [quotientPowAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlgOfEq_mk,
    quotMapPowAlgEquiv_mk]

include hI in
/-- Every completed quotient coefficient is represented by an element
of the original ring, through its actual algebra map. -/
theorem algebraMap_quotientPow_surjective (n : ℕ) :
    Function.Surjective
      (algebraMap R
        (AdicCompletion I R ⧸ (I.map (algebraMap R (AdicCompletion I R))) ^ n)) := by
  intro x
  let e := quotientPowAlgEquiv I hI n
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (e x)
  refine ⟨r, e.injective ?_⟩
  exact (e.commutes r).trans hr

end AdicCompletion

namespace AdicCompletion

universe u v

/-- Isomorphisms of the power quotients that commute with `f` identify the adic completions. -/
theorem exists_ringEquiv_of_quotientEquiv
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] (I : Ideal R) (J : Ideal S) (f : R →+* S)
    (e : ∀ n : ℕ, R ⧸ I ^ n ≃+* S ⧸ J ^ n)
    (he : ∀ (n : ℕ) (a : R),
      e n (Ideal.Quotient.mk (I ^ n) a) = Ideal.Quotient.mk (J ^ n) (f a)) :
    ∃ E : AdicCompletion I R ≃+* AdicCompletion J S,
      ∀ a : R, E (algebraMap R (AdicCompletion I R) a) =
        algebraMap S (AdicCompletion J S) (f a) := by
  have hcompat {m n : ℕ} (hmn : m ≤ n) (x : R ⧸ I ^ n) :
      Ideal.Quotient.factorPow J hmn (e n x) =
        e m (Ideal.Quotient.factorPow I hmn x) := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [he n a]
    change Ideal.Quotient.mk (J ^ m) (f a) = e m (Ideal.Quotient.mk (I ^ m) a)
    exact (he m a).symm
  let eA (n : ℕ) : (R ⧸ I ^ n) ≃ₐ[ℤ] (S ⧸ J ^ n) :=
    AlgEquiv.ofCommutes (e := e n) (fun _ ↦ by simp only [eq_intCast, map_intCast])
  let E := adicCompletionAlgEquivOfQuotientEquiv I J eA hcompat
  refine ⟨E.toRingEquiv, fun a ↦ ext_evalₐ fun n ↦ ?_⟩
  calc
    evalₐ J n (E (algebraMap R (AdicCompletion I R) a)) =
        e n (evalₐ I n (algebraMap R (AdicCompletion I R) a)) :=
      evalₐ_adicCompletionAlgEquivOfQuotientEquiv I J eA hcompat n _
    _ = e n (Ideal.Quotient.mk (I ^ n) a) := congrArg (e n) ((evalₐ I n).commutes a)
    _ = Ideal.Quotient.mk (J ^ n) (f a) := he n a
    _ = evalₐ J n (algebraMap S (AdicCompletion J S) (f a)) :=
      ((evalₐ J n).commutes (f a)).symm

end AdicCompletion
