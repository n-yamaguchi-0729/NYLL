/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.Definitions.HilbertSymbols.PowerClass
public import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitPowerClassRepresentation
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Reduction between the original field power-class groups -/

@[expose] public section

open ClassFieldTheory

namespace JannsenWingberg.Arithmetic

variable (K : Type*) [Field K] (m n : ℕ+) (h : (m : ℕ) ∣ (n : ℕ))

/-- Reduction keeps the same field unit as representative. -/
def powerClassReduction : PowerClassGroup K n →* PowerClassGroup K m := by
  let N := (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range
  let M := (powMonoidHom (m : ℕ) : Kˣ →* Kˣ).range
  have hNM : N ≤ M.comap (MonoidHom.id Kˣ) := by
    intro x hx
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨k, hk⟩ := h
    refine ⟨a ^ k, ?_⟩
    change (a ^ k) ^ (m : ℕ) = a ^ (n : ℕ)
    rw [← pow_mul, Nat.mul_comm k, ← hk]
  exact QuotientGroup.map N M (MonoidHom.id Kˣ) hNM

theorem powerClassReduction_powerClass (a : Kˣ) :
    powerClassReduction K m n h (powerClass K n a) = powerClass K m a := rfl

theorem powerClassReduction_surjective : Function.Surjective (powerClassReduction K m n h) := by
  intro x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective
    ((powMonoidHom (m : ℕ) : Kˣ →* Kˣ).range) x
  exact ⟨powerClass K n a, powerClassReduction_powerClass K m n h a⟩

/-- The actual kernel consists exactly of m-th powers in the source
power-class group. This identifies the reduction kernel without choosing a
different quotient or a different module structure. -/
theorem powerClassReduction_eq_one_iff (x : PowerClassGroup K n) :
    powerClassReduction K m n h x = 1 ↔ ∃ y : PowerClassGroup K n, y ^ (m : ℕ) = x := by
  constructor
  · intro hx
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective
      ((powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range) x
    change powerClassReduction K m n h (powerClass K n a) = 1 at hx
    rw [powerClassReduction_powerClass] at hx
    have ha : a ∈ (powMonoidHom (m : ℕ) : Kˣ →* Kˣ).range :=
      (QuotientGroup.eq_one_iff a).mp hx
    obtain ⟨b, hb⟩ := ha
    refine ⟨powerClass K n b, ?_⟩
    change (powerClass K n b) ^ (m : ℕ) = powerClass K n a
    rw [← map_pow]
    exact congrArg (powerClass K n) hb
  · rintro ⟨y, rfl⟩
    rw [map_pow]
    exact powerClassGroup_pow_eq_one K m (powerClassReduction K m n h y)

end JannsenWingberg.Arithmetic
