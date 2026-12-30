/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Finiteness.Basic

import Mathlib.Algebra.Module.SnakeLemma

/-! # Finite kernel via the connecting homomorphism -/

@[expose] public section

universe u

open LinearMap

namespace TwoChartCech

theorem kerMap_injective_of_H0_eq_zero
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {K0 K1 E0 E1 S0 S1 : Type u}
    [AddCommGroup K0] [Module R K0] [AddCommGroup K1] [Module R K1]
    [AddCommGroup E0] [Module R E0] [AddCommGroup E1] [Module R E1]
    [AddCommGroup S0] [Module R S0] [AddCommGroup S1] [Module R S1]
    (dK : K0 →ₗ[R] K1) (dE : E0 →ₗ[R] E1) (dS : S0 →ₗ[R] S1)
    (i0 : K0 →ₗ[R] E0) (i1 : K1 →ₗ[R] E1) (p0 : E0 →ₗ[R] S0) (p1 : E1 →ₗ[R] S1)
    (hi : dE ∘ₗ i0 = i1 ∘ₗ dK) (hp : dS ∘ₗ p0 = p1 ∘ₗ dE)
    (hi1 : Function.Injective i1) (hp0 : Function.Surjective p0)
    (hex0 : LinearMap.range i0 = LinearMap.ker p0) (hex1 : LinearMap.range i1 = LinearMap.ker p1)
    (hE : LinearMap.ker dE = ⊥) [Module.Finite R (K1 ⧸ LinearMap.range dK)] :
    Module.Finite R (LinearMap.ker dS) := by
  have row₀ := LinearMap.exact_iff.mpr hex0.symm
  have row₁ := LinearMap.exact_iff.mpr hex1.symm
  let δ := SnakeLemma.δ' dK dE dS i0 p0 row₀ i1 p1 row₁ hi.symm hp.symm
    _ (exact_subtype_ker_map dS) _ (exact_map_mkQ_range dK) hp0 hi1
  have connecting : Function.Exact (kerMap dE dS p0 p1 hp) δ :=
    SnakeLemma.exact_δ'_right dK dE dS i0 p0 row₀ i1 p1 row₁ hi.symm hp.symm
      _ (exact_subtype_ker_map dE) _ (exact_subtype_ker_map dS) _ (exact_map_mkQ_range dK)
      hp0 hi1 _ (LinearMap.ext fun _ => rfl) Subtype.val_injective
  refine Module.Finite.of_injective δ ((injective_iff_map_eq_zero _).mpr ?_)
  intro z hz
  obtain ⟨x, rfl⟩ := (connecting z).mp hz
  have hx : x.val ∈ (⊥ : Submodule R E0) := hE.le x.property
  rw [Submodule.mem_bot] at hx
  have zero : x = 0 := Subtype.ext hx
  rw [zero, map_zero]

end TwoChartCech
