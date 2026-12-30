/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Tactic.Conv
public import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.Algebraic.Integral
import StacksFrontier.FieldTheory.IsAlgClosed.TranscendentalTranslation

/-!
# Translation of a transcendental element by a scalar
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Foundations.FieldTheory.Proofs
namespace IsAlgClosed_exists_algEquiv_apply_eq_add_algebraMap_of_transcendental

open MvPolynomial

namespace TranslateTranscendental

variable {K : Type*} [Field K] {ι : Type*}

/-- The polynomial algebra map translating each variable by the corresponding scalar. -/
noncomputable def shift (c : ι → K) : MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
  aeval fun i => X i + C (c i)

@[scoped simp] theorem shift_X (c : ι → K) (i : ι) : shift c (X i) = X i + C (c i) :=
  aeval_X (fun j => X j + C (c j)) i

theorem shift_add (c d : ι → K) : (shift c).comp (shift d) = shift (c + d) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.coe_comp, Function.comp_apply, shift_X, map_add, algHom_C, algebraMap_eq,
    Pi.add_apply, add_assoc]

theorem shift_zero : shift (0 : ι → K) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  change shift (0 : ι → K) (X i) = X i
  rw [shift_X, Pi.zero_apply, map_zero, add_zero]

theorem shift_comp_shift_neg (c : ι → K) : (shift c).comp (shift (-c)) = AlgHom.id K _ := by
  rw [shift_add, add_neg_cancel, shift_zero]

theorem shift_neg_comp_shift (c : ι → K) : (shift (-c)).comp (shift c) = AlgHom.id K _ := by
  rw [shift_add, neg_add_cancel, shift_zero]

/-- Translation with the opposite translation as inverse. -/
noncomputable def shiftEquiv (c : ι → K) : MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K :=
  AlgEquiv.ofAlgHom (shift c) (shift (-c)) (shift_comp_shift_neg c) (shift_neg_comp_shift c)

@[scoped simp] theorem shiftEquiv_X (c : ι → K) (i : ι) : shiftEquiv c (X i) = X i + C (c i) :=
  shift_X c i

@[scoped simp] theorem shiftEquiv_C (c : ι → K) (k : K) : shiftEquiv c (C k) = C k :=
  (shiftEquiv c).commutes k

end TranslateTranscendental

/-- Scaling a transcendental element reduces translation by a nonzero scalar to translation
by one over the same base field. -/
theorem _root_.IsAlgClosed.exists_algEquiv_apply_eq_add_algebraMap_of_transcendental
    (K K' : Type*) [Field K] [Field K'] [Algebra K K'] [IsAlgClosed K']
    (t : K') (ht : Transcendental K t) (a : K) :
    ∃ τ : K' ≃ₐ[K] K', τ t = t + algebraMap K K' a := by
  by_cases ha : a = 0
  · refine ⟨AlgEquiv.refl, ?_⟩
    change t = _
    rw [ha, map_zero, add_zero]
  have ne : algebraMap K K' a ≠ 0 := (map_ne_zero_iff _ (algebraMap K K').injective).mpr ha
  let z := t / algebraMap K K' a
  have recover : z * algebraMap K K' a = t := div_mul_cancel₀ t ne
  have hz : Transcendental K z := by
    intro h
    apply ht
    rw [← recover]
    exact h.mul (isAlgebraic_algebraMap a)
  obtain ⟨σ, move⟩ := IsAlgClosed.exists_algEquiv_apply_eq_add_one hz
  refine ⟨σ, ?_⟩
  calc
    σ t = σ (z * algebraMap K K' a) := congrArg σ recover.symm
    _ = t + algebraMap K K' a := by
      rw [map_mul, σ.commutes, move, add_mul, recover, one_mul]

end IsAlgClosed_exists_algEquiv_apply_eq_add_algebraMap_of_transcendental
end AlgebraicCurves.Foundations.FieldTheory.Proofs
end ProofImplementation
