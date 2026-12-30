/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PrimePowerPowerClassCardinality
public import Nyll.JannsenWingberg.Arithmetic.PadicLocalParameters

/-! # Prime-power classes with the original finite p-adic degree -/

@[expose] public section

open LocalFieldTheory
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

/-- The actual p^s-power quotient of the original field has the expected
cardinality, with the degree measured using the original p-adic algebra. -/
theorem card_padicFiniteExtension_primePowerClasses (p : ℕ) [Fact p.Prime]
    (K : Type*) [Field K] [Algebra ℚ_[p] K]
    [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    [Valuation.HasExtension (ValuativeRel.valuation ℚ_[p]) (ValuativeRel.valuation K)]
    (s : ℕ) {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ s)) :
    Nat.card (Kˣ ⧸ (powMonoidHom (p ^ s) : Kˣ →* Kˣ).range) =
      (p ^ s) ^ (Module.finrank ℚ_[p] K + 2) := by
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  have hParameters := padicFiniteExtension_localParameters p K
  have hCard := card_primePowerClasses_of_primitiveRoot K p s hζ hParameters.1
  rw [hParameters.2] at hCard
  exact hCard

end JannsenWingberg.Arithmetic
