/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Frobenius.DisjointWeights
public import Nyll.EtaleCohomology.Frobenius.CoinvariantSplitting

/-!
# Bounding the kernel on the geometrically constant part

In the application the geometric representations form the short exact
sequence of the ambient cohomology, the fibre cohomology, and its
quotient by ambient classes. The left-hand term is geometrically
constant. Only dimension comparisons are needed for top cohomology,
so no natural choice of the three trace isomorphisms is required.
-/

public section

open Representation Stacks.EtaleCohomology

namespace EtaleCohomology

variable {k Γ : Type*} [Field k] [Group Γ]
    {A V B : Type*} [AddCommGroup A] [Module k A] [FiniteDimensional k A]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [AddCommGroup B] [Module k B] [FiniteDimensional k B]
    {ρ : Representation k Γ A} {σ : Representation k Γ V} {τ : Representation k Γ B}

/-- Purity on the top cohomology of the constant part and the strict
upper bound for the preceding boundary source imply that no nonzero
class of the subrepresentation dies in geometric coinvariants. -/
theorem disjoint_coinvariants_ker_of_exact_weights
    (i : IntertwiningMap ρ σ) (q : IntertwiningMap σ τ)
    (he : Function.Exact i q) (hq : Function.Surjective q)
    {C D E F : Type*} [AddCommGroup C] [Module k C] [FiniteDimensional k C]
    [AddCommGroup D] [Module k D] [FiniteDimensional k D]
    [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    [AddCommGroup F] [Module k F]
    (δ : C →ₗ[k] D) (u : D →ₗ[k] E) (v : E →ₗ[k] F)
    (hu : Function.Exact δ u) (hv : Function.Exact u v) (hs : Function.Surjective v)
    (eA : D ≃ₗ[k] A) (eV : E ≃ₗ[k] σ.Coinvariants) (eB : F ≃ₗ[k] τ.Coinvariants)
    {N : ℕ} (hN : 1 < N) {ι : k →+* ℂ} {w : ℤ}
    (φ : Module.End k C) (ψ : Module.End k D)
    (hδ : ∀ x, δ (φ x) = ψ (δ x))
    (hφ : IsCharpolyNormMixedOfWeightLE N ι (w + 1) φ)
    (hψ : ∀ z : ℂ, (ψ.charpoly.map ι).IsRoot z →
      ‖z‖ = (N : ℝ) ^ (((w + 2 : ℤ) : ℝ) / 2)) :
    Disjoint (LinearMap.range i.toLinearMap) (Coinvariants.ker σ) := by
  apply disjoint_coinvariants_ker_of_finrank i q he hq
  rw [← eA.finrank_eq, ← eV.finrank_eq, ← eB.finrank_eq]
  exact finrank_eq_add_of_exact_coprime_charpoly φ ψ δ u v hδ
    (isCoprime_charpoly_of_norm_bounds (i := w + 1) (j := w + 2) hN (by omega) hφ hψ) hu hv hs

end EtaleCohomology
