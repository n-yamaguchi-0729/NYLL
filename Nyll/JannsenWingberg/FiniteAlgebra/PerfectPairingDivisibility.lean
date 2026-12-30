/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.RingTheory.Ideal.Span

/-! # Scalar divisibility detected by a perfect pairing -/

public section

namespace ProCGroups.FiniteAlgebra

universe u v

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- A vector in a projective module is divisible by a scalar precisely when its pairing
with every vector is divisible by that scalar. -/
theorem exists_smul_eq_iff_pairing_mem_span [Module.Projective R M]
    (b : M ≃ₗ[R] Module.Dual R M) (r : R) (x : M) :
    (∃ y : M, r • y = x) ↔ ∀ z : M, b x z ∈ Ideal.span {r} := by
  constructor
  · rintro ⟨y, rfl⟩ z
    rw [map_smul]
    exact Ideal.mem_span_singleton'.mpr ⟨b y z, mul_comm _ _⟩
  · intro h
    let I := Ideal.span {r}
    let m : R →ₗ[R] I := (LinearMap.mulRight R r).codRestrict I
      (fun a => Ideal.mem_span_singleton'.mpr ⟨a, rfl⟩)
    have hm : Function.Surjective m := by
      intro i
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp i.property
      exact ⟨a, Subtype.ext ha⟩
    obtain ⟨l, hl⟩ := Module.projective_lifting_property m ((b x).codRestrict I h) hm
    refine ⟨b.symm l, b.injective ?_⟩
    rw [map_smul, b.apply_symm_apply]
    ext z
    have hz := congrArg Subtype.val (DFunLike.congr_fun hl z)
    change l z * r = b x z at hz
    exact (mul_comm _ _).trans hz

end ProCGroups.FiniteAlgebra
