/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PadicPowerClassFree
public import Nyll.JannsenWingberg.Arithmetic.IntegralKummerPowerClassCharacter
public import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitPowerClassRepresentation
public import Nyll.ProCGroups.ProP.ContinuousH1

/-! # Freeness of the actual integral first cohomology of a finite p-adic field -/

public section

open ClassFieldTheory LocalFieldTheory ClassFieldTower.ProP
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

attribute [local instance] continuousH1ZModModule

/-- The actual continuous H1 over Z/(p^s) is free of rank [K:Qp]+2,
using the original finite p-adic algebra and a specified primitive root in K. -/
theorem nonempty_padicFiniteExtension_integralH1Equiv
    (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]
    (s : ℕ) (hs : 0 < s) {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ s)) :
    Nonempty ((Fin (Module.finrank ℚ_[p] K + 2) → ZMod (p ^ s)) ≃ₗ[ZMod (p ^ s)]
      ContinuousH1ZMod (p := p ^ s) (G := Gal(SeparableClosure K/K))) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  let n : ℕ+ := ⟨p ^ s, pow_pos (Fact.out : p.Prime).pos s⟩
  let : Module (ZMod (p ^ s)) (Additive (PowerClassGroup K n)) := powerClassZModModule K n
  have hn : ((n : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr n.pos.ne'
  obtain ⟨eFree⟩ := nonempty_padicFiniteExtension_primePowerPowerClassEquiv p K s hs hζ
  obtain ⟨eK, _⟩ := exists_integralKummerPowerClassCharacterEquiv K n hn hζ
  let eP : (Fin (Module.finrank ℚ_[p] K + 2) → ZMod (p ^ s)) ≃ₗ[ZMod (p ^ s)]
      Additive (PowerClassGroup K n) := eFree
  let eC : Additive (PowerClassGroup K n) ≃ₗ[ZMod (p ^ s)]
      ContinuousH1ZMod (p := p ^ s) (G := Gal(SeparableClosure K/K)) := eK
  exact ⟨eP.trans eC⟩

end JannsenWingberg.Arithmetic
