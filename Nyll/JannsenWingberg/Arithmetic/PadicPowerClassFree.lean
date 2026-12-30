/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PowerClassBasisLifting
public import Nyll.JannsenWingberg.Arithmetic.PadicPowerClassCardinality
public import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitPowerClassRepresentation
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.Nat.Basic

/-! # Freeness of the original finite p-adic field's prime-power classes -/

public section

open ClassFieldTheory LocalFieldTheory Module
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

/-- The actual power classes over Z/(p^s) are free of rank [K:Qp]+2 when
that original field contains the specified primitive p^s-th root. -/
theorem nonempty_padicFiniteExtension_primePowerPowerClassEquiv
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]
    (s : ℕ) (hs : 0 < s) {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ s)) :
    let n : ℕ+ := ⟨p ^ s, pow_pos (Fact.out : p.Prime).pos s⟩
    let _ : Module (ZMod (p ^ s)) (Additive (PowerClassGroup K n)) :=
      powerClassZModModule K n
    Nonempty ((Fin (Module.finrank ℚ_[p] K + 2) → ZMod (p ^ s)) ≃ₗ[ZMod (p ^ s)]
      Additive (PowerClassGroup K n)) := by
  intro n instModq
  let hp : p.Prime := Fact.out
  let d := Module.finrank ℚ_[p] K + 2
  let m : ℕ+ := ⟨p, hp.pos⟩
  let V := Additive (PowerClassGroup K m)
  let : Module (ZMod p) V := powerClassZModModule K m
  obtain ⟨ξ, hξ⟩ : ∃ ξ : K, IsPrimitiveRoot ξ p := by
    cases s with
    | zero => exact ((Nat.lt_irrefl 0) hs).elim
    | succ k =>
      exact ⟨ζ ^ (p ^ k), IsPrimitiveRoot.pow (pow_pos hp.pos (k + 1)) hζ (pow_succ p k)⟩
  have hCardp₀ := card_padicFiniteExtension_primePowerClasses p K 1
    (show IsPrimitiveRoot ξ (p ^ 1) from by simpa only [pow_one] using hξ)
  have hCardp : Nat.card V = p ^ d := by
    calc
      Nat.card V = Nat.card (PowerClassGroup K m) :=
        Nat.card_congr (Additive.toMul : V ≃ PowerClassGroup K m)
      _ = p ^ d := by
        change Nat.card (Kˣ ⧸ (powMonoidHom p : Kˣ →* Kˣ).range) = p ^ d
        simpa only [pow_one] using hCardp₀
  have hV : Nat.card V ≠ 0 := by
    rw [hCardp]
    exact pow_ne_zero d hp.ne_zero
  let : Finite V := Nat.finite_of_card_ne_zero hV
  let : Module.Finite (ZMod p) V := Module.Finite.of_finite
  have hPow : p ^ Module.finrank (ZMod p) V = p ^ d := by
    calc
      _ = Nat.card V := by
        simpa only [Nat.card_zmod] using
          (Module.natCard_eq_pow_finrank (K := ZMod p) (V := V)).symm
      _ = _ := hCardp
  have hDim : Module.finrank (ZMod p) V = d := Nat.pow_right_injective hp.two_le hPow
  let b : Basis (Fin d) (ZMod p) V := Module.finBasisOfFinrankEq (ZMod p) V hDim
  have hCardq := card_padicFiniteExtension_primePowerClasses p K s hζ
  obtain ⟨e, _⟩ := exists_primePowerPowerClassEquiv_lifting_basis K p s hs d hCardq b
  exact ⟨e⟩

end JannsenWingberg.Arithmetic
