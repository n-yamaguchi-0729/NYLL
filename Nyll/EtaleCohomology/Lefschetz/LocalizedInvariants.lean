/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RepresentationTheory.Invariants
public import Nyll.EtaleCohomology.Classical.LocalizedTorsion

/-!
# Invariant classes after rationalization

The group may be infinite and the integral module may have torsion. A single
regular scalar annihilates the entire torsion submodule of a Noetherian module.
After clearing denominators this turns a rational invariant into an integral
invariant up to an invertible scalar.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct nonZeroDivisors

namespace EtaleCohomology.Lefschetz

variable {R M V G : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup V] [Module R V] [Group G]
    (K : Type*) [CommRing K] [Algebra R K]

/-- Extend an integral monodromy representation by scalars. -/
def scalarExtension (ρ : Representation R G V) : Representation K G (K ⊗[R] V) :=
  (Module.End.baseChangeHom (R := R) (M := V) (A := K)).toMonoidHom.comp ρ

variable [IsLocalization R⁰ K] [IsNoetherian R V]

/-- An integral range equal to the fixed submodule remains so after localization.
Only the target has to be Noetherian. -/
theorem range_baseChange_eq_invariants (f : M →ₗ[R] V) (ρ : Representation R G V)
    (h : LinearMap.range f = ρ.invariants) :
    LinearMap.range (f.baseChange K) = (scalarExtension K ρ).invariants := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    intro g
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul k m =>
      have hm : f m ∈ ρ.invariants := h ▸ LinearMap.mem_range_self f m
      change (ρ g).baseChange K _ = _
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, hm g]
  · intro y hy
    obtain ⟨⟨v, b⟩, hv⟩ := IsLocalizedModule.surj R⁰ (TensorProduct.mk R K V 1) y
    change b.val • y = (1 : K) ⊗ₜ[R] v at hv
    obtain ⟨a, ha⟩ := Classical.exists_uniform_annihilator (R := R) (V := V) K
    have hfix : a.val • v ∈ ρ.invariants := by
      intro g
      rw [map_smul, ← sub_eq_zero, ← smul_sub]
      apply ha
      rw [TensorProduct.tmul_sub, sub_eq_zero]
      have hg := congrArg (scalarExtension K ρ g) hv
      rw [LinearMap.map_smul_of_tower, hy g, hv] at hg
      exact hg.symm
    obtain ⟨m, hm⟩ := h.ge hfix
    apply (Submodule.smul_mem_iff_of_isUnit _ (IsLocalization.map_units K (a * b))).mp
    rw [IsScalarTower.algebraMap_smul, Submonoid.coe_mul, mul_smul, hv]
    refine ⟨(1 : K) ⊗ₜ[R] m, ?_⟩
    rw [LinearMap.baseChange_tmul, hm, TensorProduct.tmul_smul]

end EtaleCohomology.Lefschetz
