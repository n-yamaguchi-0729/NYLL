/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Profinite.ProfinitePower

/-! # The cyclotomic coefficients of the two normalized auxiliary averages -/

public section

namespace JannsenWingberg

open ClassFormation

local notation "π₂" => primeIdempotent (Subtype.mk 2 Nat.prime_two)

variable {p : ℕ} [Fact p.Prime] {G : Type*}
  [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]

/-- The exact coefficients of the two auxiliary averages are the inverse
mod-`p` cyclotomic character on their averaging elements. -/
theorem wildAuxiliaryCoefficients_eq_invCharacter
    (χ : G →* ℤ_[p]ˣ) (σ τ : G) (h : ℤ_[p]ˣ)
    (hσ : χ σ = 1) (hτ : χ τ = h) (hh : h ^ (p - 1) = 1) :
    let R := ZMod (p ^ 1)
    let U := (profinitePower τ π₂) ^ (p + 1)
    let V := profinitePower σ π₂ * (profinitePower τ π₂) ^ ((p - 1) / 2)
    let h₂ := h ^ (zHatReduction (p - 1) (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) π₂).val
    let red := PadicInt.toZModPow (p := p) 1
    let χ₀ := (Units.map red.toMonoidHom).comp χ
    red (↑((h₂⁻¹) ^ (p + 1)) : ℤ_[p]) = (↑(χ₀ U)⁻¹ : R) ∧
    red (↑((h₂⁻¹) ^ ((p - 1) / 2)) : ℤ_[p]) = (↑(χ₀ V)⁻¹ : R) := by
  intro R U V h₂ red χ₀
  let : NeZero (p ^ 1) := ⟨(pow_pos (Fact.out : p.Prime).pos _).ne'⟩
  let : TopologicalSpace Rˣ := ⊥
  let : DiscreteTopology Rˣ := ⟨rfl⟩
  let f : G →ₜ* Rˣ := ⟨χ₀, continuous_of_discreteTopology⟩
  let r := Units.map red.toMonoidHom
  have hfσ : f σ = 1 := by change r (χ σ) = 1; rw [hσ, map_one]
  have hfτ : f τ = r h := by change r (χ τ) = _; rw [hτ]
  have hPow : f τ ^ (p - 1) = 1 := by rw [hfτ, ← map_pow, hh, map_one]
  have hPred := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hσ₂ : χ₀ (profinitePower σ π₂) = 1 := by
    change f (profinitePower σ π₂) = 1
    rw [map_profinitePower, hfσ, one_profinitePower]
  have hτ₂ : χ₀ (profinitePower τ π₂) = r h₂ := by
    change f (profinitePower τ π₂) = r h₂
    rw [map_profinitePower, profinitePower_eq_pow_reduction _ hPred hPow, hfτ]
    exact (map_pow r h _).symm
  have hred (m : ℕ) :
      red (↑((h₂⁻¹) ^ m) : ℤ_[p]) = (↑((r h₂) ^ m)⁻¹ : R) := by
    change (↑(r (h₂⁻¹ ^ m)) : R) = _
    rw [map_pow, map_inv, inv_pow]
  constructor
  · change _ = (↑(χ₀ ((profinitePower τ π₂) ^ (p + 1)))⁻¹ : R)
    rw [map_pow, hτ₂, hred]
  · change _ = (↑(χ₀ (profinitePower σ π₂ * (profinitePower τ π₂) ^ ((p - 1) / 2)))⁻¹ : R)
    rw [map_mul, map_pow, hσ₂, hτ₂, one_mul, hred]

end JannsenWingberg
