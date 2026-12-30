/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.FiniteAlgebra.RepresentationDual

/-! # Extending a marked regular comparison across the two fixed scalar lines -/

public section

namespace Representation

variable {R G H K M N : Type*} [CommRing R] [Group G]
  [AddCommGroup H] [Module R H] [AddCommGroup K] [Module R K]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- A regular isometry preserving its marked functional extends through the
supplied marked-plane charts. It retains both scalar coordinates and the full
pairing and functional, using exactly the two charts provided by the caller. -/
theorem exists_markedPlane_comparison
    (τ : Representation R G R) (ρ : Representation R G H) (σ : Representation R G K)
    (ρM : Representation R G M) (ρN : Representation R G N)
    (eM : (((trivial R G R).prod τ).prod ρM).Equiv ρ)
    (eN : (((trivial R G R).prod τ).prod ρN).Equiv σ) (f : ρM.Equiv ρN)
    (B : H → H → R) (C : K → K → R) (b : M → M → R) (c : N → N → R)
    (β : H → R) (γ : K → R) (β₀ : M → R) (γ₀ : N → R)
    (hB : ∀ x y : (R × R) × M,
      B (eM x) (eM y) = x.1.2 * y.1.1 - x.1.1 * y.1.2 + b x.2 y.2)
    (hC : ∀ x y : (R × R) × N,
      C (eN x) (eN y) = x.1.2 * y.1.1 - x.1.1 * y.1.2 + c x.2 y.2)
    (hForm : ∀ x y, c (f x) (f y) = b x y)
    (hβ : ∀ x : (R × R) × M, β (eM x) = β₀ x.2)
    (hγ : ∀ x : (R × R) × N, γ (eN x) = γ₀ x.2)
    (hMarked : ∀ x, γ₀ (f x) = β₀ x) :
    ∃ e : ρ.Equiv σ,
      (∀ x : (R × R) × M, e (eM x) = eN (x.1, f x.2)) ∧
      (∀ x y, C (e x) (e y) = B x y) ∧ ∀ x, γ (e x) = β x := by
  let d := (Equiv.refl ((trivial R G R).prod τ)).prodCongr f
  let e := eM.symm.trans (d.trans eN)
  have he (x : (R × R) × M) : e (eM x) = eN (x.1, f x.2) := by
    change eN (d (eM.symm (eM x))) = eN (x.1, f x.2)
    rw [eM.symm_apply_apply]
    rfl
  refine ⟨e, he, ?_, ?_⟩
  · intro x y
    obtain ⟨x₀, rfl⟩ := eM.surjective x
    obtain ⟨y₀, rfl⟩ := eM.surjective y
    change C (e (eM x₀)) (e (eM y₀)) = B (eM x₀) (eM y₀)
    rw [he, he, hC, hB, hForm]
  · intro x
    obtain ⟨x₀, rfl⟩ := eM.surjective x
    change γ (e (eM x₀)) = β (eM x₀)
    rw [he, hγ, hβ, hMarked]

end Representation
