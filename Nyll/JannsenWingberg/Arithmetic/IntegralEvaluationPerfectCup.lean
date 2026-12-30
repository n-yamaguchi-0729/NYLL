/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.IntegralKummerEvaluationCharacter
public import Nyll.JannsenWingberg.Arithmetic.IntegralKummerCupEvaluation
public import Nyll.JannsenWingberg.Arithmetic.IntegralPerfectCup
public import Nyll.JannsenWingberg.Cohomology.IntegralCupAlternating

/-! # The actual integral perfect cup with its specified evaluation character -/

public section

open CategoryTheory ClassFieldTheory.Brauer ClassFieldTower.Cohomology ClassFieldTower.ProP
open ContinuousCohomology KummerTheory LocalFieldTheory TopRep
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

noncomputable section

universe u

attribute [local instance] separableAbsoluteGalois_locallyCompact
attribute [local instance] continuousH1ZModModule

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K] (q : ℕ+)

local notation "qNat" => (q : ℕ)
local notation "Ω" => SeparableClosure K
local notation "Absolute" => Gal(Ω/K)
local notation "H" => ContinuousH1ZMod (p := qNat) (G := Absolute)
local notation "Mu[" n "]" => separableMuTopRep K n

local instance integralEvaluationCupNeZero : NeZero qNat := ⟨q.pos.ne'⟩

/-- The specified base root gives the actual perfect alternating cup, while
evaluation at the specified element gives its dual character with zero Bockstein.
The evaluating element is required to fix the q²-th roots of unity. -/
theorem exists_integralEvaluationPerfectCup (hOdd : Odd qNat)
    {ζ₁ : K} (hζ₁ : IsPrimitiveRoot ζ₁ qNat) {ζ₂ : Ω}
    (hζ₂ : IsPrimitiveRoot ζ₂ (qNat ^ 2))
    (hRoot : ζ₂ ^ qNat = algebraMap K Ω ζ₁) (g : Absolute)
    (hg₂ : ∀ x : Mu[qNat ^ 2], (Mu[qNat ^ 2]).ρ g x = x) :
    let tr := integralH2TraceAtPrimitiveRoot K q (Nat.cast_ne_zero.mpr q.pos.ne') hζ₁
    ∃ (b : H ≃ₗ[ZMod qNat] (H →ₗ[ZMod qNat] ZMod qNat)) (w : H),
      (∀ x y, b x y = tr (continuousH1CupProductLifted (p := qNat) (G := Absolute) x y)) ∧
      (∀ x, b x x = 0) ∧
      (∀ c, b w c = c (Additive.ofMul g)) ∧ integralBockstein q w = 0 := by
  intro tr
  let hζΩ := hζ₁.map_of_injective (f := algebraMap K Ω) (algebraMap K Ω).injective
  have hζPow : IsPrimitiveRoot (ζ₂ ^ qNat) qNat := hRoot.symm ▸ hζΩ
  have hBase : (primitiveRoots qNat K).Nonempty :=
    ⟨ζ₁, (mem_primitiveRoots q.pos).mpr hζ₁⟩
  have hg₁ (x : Mu[qNat]) : (Mu[qNat]).ρ g x = x := by
    apply Subtype.ext
    apply Additive.toMul.injective
    exact nthRootsOfUnity_fixed (K := K) (L := Ω) q
      (nthRootsOfUnityInBase_of_primitiveRoots (K := K) (L := Ω) q hBase)
      g (show Additive Ωˣ from x.val).toMul (congrArg Additive.toMul x.property)
  obtain ⟨w, hw, hBock⟩ := exists_integralKummerEvaluationCharacter K q hζ₂ hζPow g hg₁ hg₂
  have hwBase : ∀ y, primeCharacterKummerPairing K q (Nat.cast_ne_zero.mpr q.pos.ne')
      (integralCharacterClass w) y = kummerEvaluationFunctional K qNat hζΩ g hg₁ y := by
    simpa only [hRoot] using hw
  obtain ⟨b, hb⟩ := exists_perfectIntegralCharacterCup K q
    (Nat.cast_ne_zero.mpr q.pos.ne') hζ₁
  refine ⟨b, w, hb, fun x => ?_, fun c => ?_, hBock⟩
  · rw [hb, integralCharacter_selfCup_eq_zero hOdd, map_zero]
  · exact (hb w c).trans
      (integralH2TraceAtPrimitiveRoot_cup_eq_eval_of_kummerEval K q
        (Nat.cast_ne_zero.mpr q.pos.ne') hζ₁ g w hg₁ hwBase c)

end

end JannsenWingberg.Arithmetic
