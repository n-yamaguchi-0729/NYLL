/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.Basic

/-! # Graded descent through two tensor presentations -/

public section

universe u

open TensorProduct

/-- The transition between the two scalar extensions respects the coefficient
maps, restricts to each homogeneous piece and has the prescribed equalizer. -/
theorem Algebra.TensorProduct.descent_datum_trans_symm_of_apply_tmul
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S']
    (A' : Type u) [CommRing A'] [Algebra S A'] [Algebra S' A'] [IsScalarTower S S' A']
    (𝒜' : ℕ → Submodule S' A')
    (A'' : Type u) [CommRing A''] [Algebra (S' ⊗[S] S') A''] [Algebra S A'']
    [IsScalarTower S (S' ⊗[S] S') A'']
    (𝒜'' : ℕ → Submodule (S' ⊗[S] S') A'')
    (ϑ₁ ϑ₂ : A' →ₐ[S] A'')
    (hϑ₁lin : ∀ (s : S') (a : A'), ϑ₁ (s • a) = algebraMap (S' ⊗[S] S') A'' (s ⊗ₜ 1) * ϑ₁ a)
    (hϑ₂lin : ∀ (s : S') (a : A'), ϑ₂ (s • a) = algebraMap (S' ⊗[S] S') A'' (1 ⊗ₜ s) * ϑ₂ a)
    (hϑ₁deg : ∀ n, ∀ a ∈ 𝒜' n, ϑ₁ a ∈ 𝒜'' n)
    (hspan₂ : ∀ n, 𝒜'' n ≤ Submodule.span (S' ⊗[S] S') (ϑ₂ '' (𝒜' n : Set A')))
    (β₁ : A' ⊗[S] S' ≃ₐ[S] A'')
    (hβ₁ : ∀ (a : A') (t : S'), β₁ (a ⊗ₜ t) = ϑ₁ a * algebraMap (S' ⊗[S] S') A'' (1 ⊗ₜ t))
    (β₂ : S' ⊗[S] A' ≃ₐ[S] A'')
    (hβ₂ : ∀ (s : S') (a : A'), β₂ (s ⊗ₜ a) = algebraMap (S' ⊗[S] S') A'' (s ⊗ₜ 1) * ϑ₂ a) :
    let φ : A' ⊗[S] S' ≃ₐ[S] S' ⊗[S] A' := β₁.trans β₂.symm
    φ.toAlgHom.comp (Algebra.TensorProduct.map (IsScalarTower.toAlgHom S S' A') (AlgHom.id S S')) =
        Algebra.TensorProduct.map (AlgHom.id S S') (IsScalarTower.toAlgHom S S' A') ∧
      (∀ (n : ℕ) (a : A'), a ∈ 𝒜' n → ∀ t : S',
        φ (a ⊗ₜ t) ∈ ((𝒜' n).restrictScalars S).baseChange S') ∧
      (∀ a : A',
        a ∈ AlgHom.equalizer (φ.toAlgHom.comp
            (Algebra.TensorProduct.includeLeft : A' →ₐ[S] A' ⊗[S] S'))
              (Algebra.TensorProduct.includeRight : A' →ₐ[S] S' ⊗[S] A') ↔
          ϑ₁ a = ϑ₂ a) := by
  intro φ
  have compare (x : A') (y : S' ⊗[S] A') (s : S') :
      φ (x ⊗ₜ[S] s) = y ↔
        ϑ₁ x * algebraMap (S' ⊗[S] S') A'' (1 ⊗ₜ s) = β₂ y := by
    change β₂.symm (β₁ (x ⊗ₜ[S] s)) = y ↔ _
    rw [AlgEquiv.symm_apply_eq, hβ₁]
  refine ⟨?_, ?_, ?_⟩
  · apply Algebra.TensorProduct.ext'
    intro s t
    rw [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
    change φ (algebraMap S' A' s ⊗ₜ[S] t) = s ⊗ₜ[S] algebraMap S' A' t
    rw [compare, hβ₂, Algebra.algebraMap_eq_smul_one (A := A') s,
      Algebra.algebraMap_eq_smul_one (A := A') t, hϑ₁lin, hϑ₂lin, map_one, map_one,
      mul_one, mul_one]
  · intro n a ha t
    let V := ((𝒜' n).restrictScalars S).baseChange S'
    have stable (x : A'') (hx : x ∈ Submodule.span (S' ⊗[S] S') (ϑ₂ '' (𝒜' n : Set A'))) :
        ∀ c : S' ⊗[S] S', β₂.symm (c • x) ∈ V := by
      induction hx using Submodule.span_induction with
      | zero =>
        intro c
        rw [smul_zero, map_zero]
        exact V.zero_mem
      | add x y _ _ ix iy =>
        intro c
        rw [smul_add, map_add]
        exact V.add_mem (ix c) (iy c)
      | smul b x _ ih =>
        intro c
        rw [smul_smul]
        exact ih _
      | mem x hx =>
        obtain ⟨b, hb, rfl⟩ := hx
        intro c
        induction c using TensorProduct.inductionOn with
        | add r s hr hs =>
          rw [add_smul, map_add]
          exact V.add_mem hr hs
        | tmul r s =>
          have value : β₂.symm ((r ⊗ₜ[S] s) • ϑ₂ b) = r ⊗ₜ[S] (s • b) := by
            rw [AlgEquiv.symm_apply_eq, hβ₂, hϑ₂lin, ← mul_assoc, ← map_mul,
              Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.smul_def]
          rw [value]
          exact Submodule.tmul_mem_baseChange_of_mem r
            (show s • b ∈ (𝒜' n).restrictScalars S from (𝒜' n).smul_mem s hb)
    change β₂.symm (β₁ (a ⊗ₜ[S] t)) ∈ V
    rw [hβ₁, mul_comm, ← Algebra.smul_def]
    exact stable _ (hspan₂ n (hϑ₁deg n a ha)) _
  · intro a
    rw [AlgHom.mem_equalizer]
    change φ (a ⊗ₜ[S] 1) = (1 : S') ⊗ₜ[S] a ↔ _
    rw [compare, hβ₂, ← Algebra.TensorProduct.one_def, map_one, one_mul, mul_one]
