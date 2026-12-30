/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.CyclotomicMarking

/-! # The tame comparison with cyclotomically trivial Frobenius -/

public section

namespace JannsenWingberg.CyclotomicMarking

open ArithmeticTame SchemeTheory

variable {p : ℕ} [Fact p.Prime]

variable (Q : Ideal (normalizationCommAlgCat ℤ_[p] (SeparableClosure ℚ_[p])).carrier) [Q.IsMaximal]

/-- The actual tame quotient admits a degree-preserving marked comparison whose Frobenius
is cyclotomically trivial and whose inertia marking has cyclotomic order `p - 1`. -/
theorem exists_normalized_padicTameEquiv {ζ : SeparableClosure ℚ_[p]}
    (hζ : IsPrimitiveRoot ζ p) :
    ∃ e : TamePresentation.Carrier p ≃ₜ* PadicTameQuotient p Q,
      (padicTameDegree p Q).comp (ContinuousMonoidHom.ofClass e) =
        TamePresentation.degree p ∧
      e (TamePresentation.tau p) = markedInertia p Q ∧
      padicTameModCyclotomicCharacter Q hζ (e (TamePresentation.sigma p)) = 1 ∧
      orderOf (padicTameModCyclotomicCharacter Q hζ (e (TamePresentation.tau p))) = p - 1 := by
  obtain ⟨σ, hdegree, hχ, horder, hrel⟩ := exists_padic_cyclotomic_marking Q hζ
  obtain ⟨e, hσ, hτ, hcomp⟩ := exists_markedTameEquiv_of_frobenius p Q σ hrel hdegree
  refine ⟨e, hcomp, hτ, ?_, ?_⟩
  · rw [hσ]
    exact hχ
  · rw [hτ]
    exact horder

end JannsenWingberg.CyclotomicMarking
