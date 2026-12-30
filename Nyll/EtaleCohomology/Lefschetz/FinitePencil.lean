/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.PencilObstruction
import Nyll.EtaleCohomology.Lefschetz.ArithmeticPencil

/-!
# Hard Lefschetz over an algebraic closure of a finite field

A failure of bijectivity leads by hyperplane induction to a pencil whose
restriction image has a degenerate pairing. The arithmetic argument
excludes exactly that obstruction.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory Scheme.Modules
open EtaleCohomology.Classical

namespace EtaleCohomology.Lefschetz

/-- Hard Lefschetz for an integral polarized variety over the algebraic
closure of a finite field, with no choice of a model in the hypotheses. -/
theorem bijective_lefschetzMap_of_finite_field_closure
    (k : Type u) [Field k] [Finite k] {K : Type u} [Field K] [IsAlgClosed K]
    [Algebra k K] [IsAlgClosure k K] {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : IsUnit (ℓ : K))
    {X : Scheme.{u}} [IsIntegral X] (n i : ℕ) (hi : i ≤ n)
    (p : X ⟶ Spec (.of K)) [IsProper p] [SmoothOfRelativeDimension n p]
    {L : X.Modules} (hL : IsInvertible L) (ha : @IsAmple X L hL.stacksLine) :
    Function.Bijective (lefschetzMap (rationalInvertibleModuleCycleClass p ℓ hℓ hL) n i hi) := by
  have := SmoothOfRelativeDimension.smooth n p
  rw [← rationalSmoothCycleClass_eq p hℓ hL]
  by_contra hf
  obtain ⟨m, -, A, hA, q, hq, hsm, M, hM, hAmp, Y, hY, j, hj, hs,
    Z, F, V, a, t, -, he, ht, haxis, hdeg⟩ :=
    exists_degenerate_pencil_of_not_bijective hℓ n i hi p hL ha hf
  exact hdeg (nondegenerate_restriction_of_finite_field_closure k hℓ q (m + 1) hM hAmp
    j F V.ι a he haxis t ht)

end EtaleCohomology.Lefschetz
