/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Lifting generators over a prime-power cyclic coefficient -/

public section

namespace ProCGroups.FiniteAlgebra

/-- Representatives modulo p generate a group killed by p^s. The proof
iterates the given remainder equation on the same homomorphism. -/
theorem surjective_of_primePower_remainders (p s : ℕ)
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] (f : M →+ N)
    (hAnn : ∀ y : N, (p ^ s) • y = 0)
    (hLift : ∀ y : N, ∃ x : M, ∃ z : N, y = f x + p • z) :
    Function.Surjective f := by
  have hIter (k : ℕ) : ∀ y : N, ∃ x : M, ∃ z : N, y = f x + (p ^ k) • z := by
    induction k with
    | zero =>
      intro y
      refine ⟨0, y, ?_⟩
      rw [map_zero, pow_zero, one_nsmul, zero_add]
    | succ k ih =>
      intro y
      obtain ⟨x, z, hz⟩ := ih y
      obtain ⟨x', z', hz'⟩ := hLift z
      refine ⟨x + (p ^ k) • x', z', ?_⟩
      calc
        y = f x + (p ^ k) • z := hz
        _ = f x + (p ^ k) • (f x' + p • z') :=
          congrArg (fun t : N => f x + (p ^ k) • t) hz'
        _ = f (x + (p ^ k) • x') + (p ^ (k + 1)) • z' := by
          rw [map_add, map_nsmul, nsmul_add, pow_succ, mul_nsmul, add_assoc,
            smul_comm (p ^ k) p z']
  intro y
  obtain ⟨x, z, hz⟩ := hIter s y
  rw [hAnn, add_zero] at hz
  exact ⟨x, hz.symm⟩

/-- The same generation criterion over Z/(p^s), using its actual module
structure and the exponent identity supplied by that structure. -/
theorem primePowerLinearMap_surjective_of_remainders (p s : ℕ)
    {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    [Module (ZMod (p ^ s)) M] [Module (ZMod (p ^ s)) N]
    (f : M →ₗ[ZMod (p ^ s)] N)
    (hLift : ∀ y : N, ∃ x : M, ∃ z : N, y = f x + p • z) :
    Function.Surjective f :=
  surjective_of_primePower_remainders p s f.toAddMonoidHom
    (fun y => ZModModule.char_nsmul_eq_zero (n := p ^ s) y) hLift

/-- Equal cardinality turns the lifted generating map into an isomorphism.
No vector-space or primality assumption on the coefficient ring is made. -/
theorem primePowerLinearMap_bijective_of_remainders_card (p s : ℕ)
    {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Finite M]
    [Module (ZMod (p ^ s)) M] [Module (ZMod (p ^ s)) N]
    (f : M →ₗ[ZMod (p ^ s)] N)
    (hLift : ∀ y : N, ∃ x : M, ∃ z : N, y = f x + p • z)
    (hCard : Nat.card M = Nat.card N) : Function.Bijective f :=
  (Nat.bijective_iff_surjective_and_card f).mpr
    ⟨primePowerLinearMap_surjective_of_remainders p s f hLift, hCard⟩

end ProCGroups.FiniteAlgebra
