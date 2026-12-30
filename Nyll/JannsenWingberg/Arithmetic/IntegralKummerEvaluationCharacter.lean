/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.IntegralKummerDuality
public import Nyll.JannsenWingberg.Arithmetic.IntegralKummerEvaluationReduction
public import Nyll.JannsenWingberg.Cohomology.IntegralBockstein

/-! # The actual evaluation character has zero cyclic Bockstein -/

public section

open CategoryTheory ClassFieldTheory.Brauer ClassFieldTower.Cohomology ClassFieldTower.ProP
open ContinuousCohomology LocalFieldTheory TopRep
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

noncomputable section

universe u

attribute [local instance] separableAbsoluteGalois_locallyCompact

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K] (q : ℕ+)

local notation "qNat" => (q : ℕ)
local notation "Ω" => SeparableClosure K
local notation "Absolute" => Gal(Ω/K)
local notation "Mu[" n "]" => separableMuTopRep K n

local instance evaluationCharacterNeZero : NeZero qNat := ⟨q.pos.ne'⟩

local instance evaluationCharacterSquareNeZero : NeZero (qNat ^ 2) :=
  ⟨pow_ne_zero _ q.pos.ne'⟩

/-- The original square-coefficient character and its reduction represent
evaluation at the same element and compatible roots. The reduction has zero
cyclic Bockstein, with this same character as its square-coefficient lift. -/
theorem exists_integralKummerEvaluationCharacter_lift {ζ : Ω}
    (hζ₂ : IsPrimitiveRoot ζ (qNat ^ 2)) (hζ₁ : IsPrimitiveRoot (ζ ^ qNat) qNat)
    (g : Absolute) (hg₁ : ∀ x : Mu[qNat], (Mu[qNat]).ρ g x = x)
    (hg₂ : ∀ x : Mu[qNat ^ 2], (Mu[qNat ^ 2]).ρ g x = x) :
    let q₂ : ℕ+ := ⟨qNat ^ 2, pow_pos q.pos 2⟩
    let hDiv := dvd_pow_self qNat (by decide : (2 : ℕ) ≠ 0)
    ∃ z : ContinuousH1ZMod (p := qNat ^ 2) (G := Absolute),
      (∀ y, primeCharacterKummerPairing K q₂
        (Nat.cast_ne_zero.mpr (pow_ne_zero 2 q.pos.ne')) (integralCharacterClass z) y =
        kummerEvaluationFunctional K (qNat ^ 2) hζ₂ g hg₂ y) ∧
      (∀ y, primeCharacterKummerPairing K q (Nat.cast_ne_zero.mpr q.pos.ne')
        (integralCharacterClass (reduceZModCharacter hDiv z)) y =
        kummerEvaluationFunctional K qNat hζ₁ g hg₁ y) ∧
      integralBockstein q (reduceZModCharacter hDiv z) = 0 := by
  intro q₂ hDiv
  have hq₂ : ((q₂ : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero 2 q.pos.ne')
  let l₂ := kummerEvaluationFunctional K (qNat ^ 2) hζ₂ g hg₂
  obtain ⟨z, hz, _⟩ := existsUnique_integralCharacterKummerFunctional K q₂ hq₂ l₂
  let w := reduceZModCharacter hDiv z
  refine ⟨z, hz, integralReduced_character_represents_kummerEvaluation K q
    hζ₂ hζ₁ g hg₁ hg₂ z hz, ?_⟩
  apply (exists_integralSquare_characterLift_iff_bockstein_eq_zero q w).mp
  exact ⟨z, fun _ => rfl⟩

/-- Actual evaluation at an element fixing the square roots of unity is represented
by an original continuous character with zero cyclic Bockstein. The field need not
contain the square roots of unity. The roots and the evaluating element are preserved. -/
theorem exists_integralKummerEvaluationCharacter {ζ : Ω}
    (hζ₂ : IsPrimitiveRoot ζ (qNat ^ 2)) (hζ₁ : IsPrimitiveRoot (ζ ^ qNat) qNat)
    (g : Absolute) (hg₁ : ∀ x : Mu[qNat], (Mu[qNat]).ρ g x = x)
    (hg₂ : ∀ x : Mu[qNat ^ 2], (Mu[qNat ^ 2]).ρ g x = x) :
    ∃ w : ContinuousH1ZMod (p := qNat) (G := Absolute),
      (∀ y, primeCharacterKummerPairing K q (Nat.cast_ne_zero.mpr q.pos.ne')
        (integralCharacterClass w) y = kummerEvaluationFunctional K qNat hζ₁ g hg₁ y) ∧
      integralBockstein q w = 0 := by
  obtain ⟨z, _, hRed, hBock⟩ :=
    exists_integralKummerEvaluationCharacter_lift K q hζ₂ hζ₁ g hg₁ hg₂
  exact ⟨reduceZModCharacter (dvd_pow_self qNat (by decide : (2 : ℕ) ≠ 0)) z, hRed, hBock⟩

end

end JannsenWingberg.Arithmetic
