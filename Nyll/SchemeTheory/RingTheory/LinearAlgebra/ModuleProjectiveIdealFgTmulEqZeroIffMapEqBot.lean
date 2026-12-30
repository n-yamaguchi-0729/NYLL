/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import StacksFrontier.RingTheory.Module.LocallyFree.FiniteProjective

/-!
# Vanishing of an element of a finite projective module after base change
-/

@[expose] public section

open scoped TensorProduct

universe u v

/-- The coordinates in a finite free module containing the projective module as a summand
generate an ideal that detects vanishing after every scalar extension. -/
theorem Module.Projective.exists_ideal_fg_forall_tmul_eq_zero_iff_map_eq_bot
    (B : Type u) [CommRing B] (M : Type v) [AddCommGroup M] [Module B M]
    [Module.Finite B M] [Module.Projective B M] (x : M) :
    ∃ J : Ideal B, J.FG ∧ ∀ (A : Type u) [CommRing A] (φ : B →+* A),
      (letI : Algebra B A :=
        φ.toAlgebra; ((1 : A) ⊗ₜ[B] x : A ⊗[B] M) = 0) ↔ Ideal.map φ J = ⊥ := by
  have hprojective : Module.Finite B M ∧ Module.Projective B M := ⟨inferInstance, inferInstance⟩
  obtain ⟨n, p, g, hpg⟩ := ((Module.finite_projective_tfae B M).out 2 3).mp hprojective
  refine ⟨Ideal.span (Set.range fun i => g x i), Submodule.fg_span (Set.finite_range _), ?_⟩
  intro A _ φ
  let : Algebra B A := φ.toAlgebra
  have hφ (b : B) : algebraMap B A b = φ b := rfl
  have hx : p (g x) = x := LinearMap.congr_fun hpg x
  have hchange : ((1 : A) ⊗ₜ[B] x : A ⊗[B] M) = 0 ↔
      ((1 : A) ⊗ₜ[B] g x : A ⊗[B] (Fin n → B)) = 0 := by
    constructor
    · intro h
      simpa only [LinearMap.lTensor_tmul, map_zero] using congrArg (LinearMap.lTensor A g) h
    · intro h
      simpa only [LinearMap.lTensor_tmul, hx, map_zero] using congrArg (LinearMap.lTensor A p) h
  let e := TensorProduct.piScalarRight B A A (Fin n)
  rw [hchange, ← e.map_eq_zero_iff, funext_iff, Ideal.map_eq_bot_iff_le_ker,
    Ideal.span_le, Set.range_subset_iff]
  simp only [e, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
    Algebra.smul_def, hφ, mul_one, Pi.zero_apply]
  exact Iff.rfl
