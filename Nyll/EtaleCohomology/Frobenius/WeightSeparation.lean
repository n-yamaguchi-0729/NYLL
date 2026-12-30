/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Frobenius separation in an exact sequence

On a smooth curve the boundary from compactly supported degree one to degree two
vanishes when the two Frobenius spectra have disjoint weights. The argument uses
Cayley–Hamilton and works with arbitrary Jordan blocks.
-/

public section

namespace EtaleCohomology

open Polynomial

variable {k A B : Type*} [Field k] [AddCommGroup A] [Module k A] [FiniteDimensional k A]
  [AddCommGroup B] [Module k B] [FiniteDimensional k B]

/-- A map intertwining two endomorphisms with coprime characteristic polynomials vanishes. -/
theorem eq_zero_of_intertwining_coprime_charpoly (F : Module.End k A) (G : Module.End k B)
    (δ : A →ₗ[k] B) (he : ∀ x, δ (F x) = G (δ x)) (h : IsCoprime F.charpoly G.charpoly) :
    δ = 0 := by
  have intertwine (p : k[X]) (x : A) : δ (aeval F p x) = aeval G p (δ x) := by
    induction p using Polynomial.induction_on generalizing x with
    | C a => simp only [aeval_C, Module.algebraMap_end_apply, map_smul]
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | monomial n a ih =>
      rw [pow_succ, ← mul_assoc, map_mul (aeval F), map_mul (aeval G), aeval_X, aeval_X,
        mul_apply_eq_comp, mul_apply_eq_comp, ih, he]
  apply LinearMap.ext
  intro x
  apply Submodule.disjoint_def.mp (disjoint_ker_aeval_of_isCoprime G h)
  · rw [LinearMap.mem_ker, ← intertwine, F.aeval_self_charpoly, LinearMap.zero_apply, map_zero]
  · rw [LinearMap.mem_ker, G.aeval_self_charpoly, LinearMap.zero_apply]

/-- In an exact sequence `A → B → C → D → 0`, separation of the Frobenius spectra
of `A` and `B` gives additivity of dimensions for the last three spaces. -/
theorem finrank_eq_add_of_exact_coprime_charpoly {C D : Type*}
    [AddCommGroup C] [Module k C] [FiniteDimensional k C] [AddCommGroup D] [Module k D]
    (F : Module.End k A) (G : Module.End k B)
    (δ : A →ₗ[k] B) (i : B →ₗ[k] C) (q : C →ₗ[k] D)
    (he : ∀ x, δ (F x) = G (δ x)) (h : IsCoprime F.charpoly G.charpoly)
    (hB : Function.Exact δ i) (hC : Function.Exact i q) (hq : Function.Surjective q) :
    Module.finrank k C = Module.finrank k B + Module.finrank k D := by
  have hi : Function.Injective i := (LinearMap.injective_iff_eq_zero_of_exact hB).mpr
    (eq_zero_of_intertwining_coprime_charpoly F G δ he h)
  rw [← q.finrank_range_add_finrank_ker, hC.linearMap_ker_eq,
    LinearMap.finrank_range_of_inj hi, LinearMap.range_eq_top.mpr hq, finrank_top, add_comm]

end EtaleCohomology
