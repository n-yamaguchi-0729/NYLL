/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.MulMemLSpaceAdd
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The dimension of a pencil times a section space

Intersect the two translated spaces in the ambient function field.
Dividing a common element by the product of the two generators leaves a
section of M − L, by using a generator attaining the bound at each place.
-/

public section

namespace AlgebraicCurve

open Submodule

theorem finrank_span_pair_mul_riemannRochSpace_add_finrank
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (L M : AlgebraicCurve.Divisor K F) {f₁ f₂ : F} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (h₁ : ∀ w : AlgebraicCurve.Place K F, 0 ≤ w.ord f₁ + L w)
    (h₂ : ∀ w : AlgebraicCurve.Place K F, 0 ≤ w.ord f₂ + L w)
    (hbpf : ∀ w : AlgebraicCurve.Place K F, w.ord f₁ + L w = 0 ∨ w.ord f₂ + L w = 0)
    [FiniteDimensional K ↥(AlgebraicCurve.riemannRochSpace M)] :
    Module.finrank K ↥(Submodule.span K {f₁, f₂} * AlgebraicCurve.riemannRochSpace M)
        + Module.finrank K ↥(AlgebraicCurve.riemannRochSpace (M - L))
      = 2 * Module.finrank K ↥(AlgebraicCurve.riemannRochSpace M) ∧
    Submodule.span K {f₁, f₂} * AlgebraicCurve.riemannRochSpace M ≤
      AlgebraicCurve.riemannRochSpace (M + L) := by
  let image (a : F) (D : Divisor K F) := (LSpace D).map (LinearMap.mulLeft K a)
  have sections : span K {f₁, f₂} ≤ LSpace L := by
    apply span_le.mpr
    rintro y (rfl | h)
    · exact mem_lSpace_iff_ord.mpr (Or.inr fun w => by linarith [h₁ w])
    · rw [Set.mem_singleton_iff] at h
      subst y
      exact mem_lSpace_iff_ord.mpr (Or.inr fun w => by linarith [h₂ w])
  have generators : f₁ ∈ span K {f₁, f₂} ∧ f₂ ∈ span K {f₁, f₂} :=
    ⟨subset_span (Set.mem_insert _ _), subset_span (Set.mem_insert_of_mem _ rfl)⟩
  refine ⟨?_, mul_le.mpr fun _ ha _ hb => ?_⟩
  swap
  · rw [add_comm]
    exact mul_mem_lSpace_add (sections ha) hb
  have join : span K {f₁, f₂} * riemannRochSpace M = image f₁ M ⊔ image f₂ M := by
    refine le_antisymm (mul_le.mpr ?_) (sup_le ?_ ?_)
    · intro x hx y hy
      obtain ⟨a, b, rfl⟩ := mem_span_pair.mp hx
      rw [add_mul, smul_mul_assoc, smul_mul_assoc]
      exact Submodule.mem_sup.mpr ⟨_, (image f₁ M).smul_mem a ⟨y, hy, rfl⟩,
        _, (image f₂ M).smul_mem b ⟨y, hy, rfl⟩, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact mul_mem_mul generators.1 hx
    · rintro _ ⟨x, hx, rfl⟩
      exact mul_mem_mul generators.2 hx
  have meet : image f₁ M ⊓ image f₂ M = image (f₁ * f₂) (M - L) := by
    refine le_antisymm ?_ ?_
    · intro y hy
      obtain ⟨z, eq⟩ : ∃ z, (f₁ * f₂) * z = y :=
        ⟨y / (f₁ * f₂), mul_div_cancel₀ _ (mul_ne_zero hf₁ hf₂)⟩
      refine ⟨z, mem_lSpace_iff_ord.mpr ?_, eq⟩
      rcases eq_or_ne z 0 with hz | hz
      · exact Or.inl hz
      right
      intro w
      rw [sub_apply]
      have bound {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (mem : y ∈ image a M)
          (e : (a * b) * z = y) : -M w ≤ w.ord b + w.ord z := by
        obtain ⟨u, hu, hu'⟩ := mem
        have same : b * z = u := mul_left_cancel₀ ha ((mul_assoc a b z).symm.trans
          (e.trans hu'.symm))
        rw [← w.ord_mul hb hz]
        exact (mem_lSpace_iff_ord.mp (same.symm ▸ hu : b * z ∈ LSpace M)).resolve_left
          (mul_ne_zero hb hz) w
      rcases hbpf w with one | two
      · have := bound hf₂ hf₁ hy.2 (by rw [mul_comm f₂, eq])
        omega
      · have := bound hf₁ hf₂ hy.1 eq
        omega
    · rintro _ ⟨z, hz, rfl⟩
      have closed {a : F} (ha : a ∈ span K {f₁, f₂}) : a * z ∈ LSpace M := by
        have t := mul_mem_lSpace_add (sections ha) hz
        rwa [add_comm L, sub_add_cancel] at t
      exact ⟨⟨_, closed generators.2, (mul_assoc _ _ _).symm⟩,
        ⟨_, closed generators.1, by change f₂ * (f₁ * z) = (f₁ * f₂) * z; ring⟩⟩
  let equiv {a : F} (ha : a ≠ 0) (D : Divisor K F) : LSpace D ≃ₗ[K] image a D :=
    Submodule.equivMapOfInjective (LinearMap.mulLeft K a) (fun _ _ eq => mul_left_cancel₀ ha eq)
      (LSpace D)
  have : FiniteDimensional K (image f₁ M) := (equiv hf₁ M).finiteDimensional
  have : FiniteDimensional K (image f₂ M) := (equiv hf₂ M).finiteDimensional
  have rank := Submodule.finrank_sup_add_finrank_inf_eq (image f₁ M) (image f₂ M)
  rw [meet, ← (equiv (mul_ne_zero hf₁ hf₂) (M - L)).finrank_eq,
    ← (equiv hf₁ M).finrank_eq, ← (equiv hf₂ M).finrank_eq] at rank
  rw [join, two_mul]
  exact rank

end AlgebraicCurve
