/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PerfectCup
public import Nyll.JannsenWingberg.Arithmetic.KummerEvaluation

/-! # Character evaluation under the primitive-root cup trace -/

public section

open CategoryTheory ClassFieldTower.Cohomology ClassFieldTower.ProP
open ClassFieldTheory.Brauer ContinuousCohomology TopRep
open KummerTheory LocalFieldTheory
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

noncomputable section

attribute [local instance] separableAbsoluteGalois_locallyCompact

universe u

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] (p : ℕ) [Fact p.Prime] [NeZero p]

local notation "Γabs" => Gal(SeparableClosure K/K)
local notation "H" => ContinuousH1ZMod (p := p) (G := Γabs)
local notation "Z" => trivialIntegralZModPLifted p Γabs
local notation "Mu" => separableMuTopRep K p

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
/-- Primitive-root transport sends a residue-valued character to a Kummer class
whose evaluation is the original character value. -/
theorem kummerEvaluationFunctional_map_primitiveCharacter
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (a : Γabs) (c : H)
    (ha : ∀ x : Mu, (Mu).ρ a x = x) :
    let hRoot := hζ.map_of_injective (f := algebraMap K (SeparableClosure K))
      (algebraMap K (SeparableClosure K)).injective
    kummerEvaluationFunctional K p hRoot a ha
      (ContinuousCohomology.map (ContinuousMonoidHom.id Γabs)
        (primitiveKummerTrivialIso K p hζ).hom 1 (integralCharacterClass c)) =
      c (Additive.ofMul a) := by
  intro hRoot
  let idG := ContinuousMonoidHom.id Γabs
  let φ : TopRep.res idG Z ⟶ Mu := (primitiveKummerTrivialIso K p hζ).hom
  let z := (characterCrossedHom c).toCocycle
  change kummerEvaluationFunctional K p hRoot a ha
    (ContinuousCohomology.map idG φ 1 (π Z 1 z)) = _
  have hm := integralCoefficient_map_π φ 1 z
  rw [hm, kummerEvaluationFunctional_apply, cohomologyOneEvaluation_π]
  change (separableMuCoordinates K p hRoot).symm
    (((homogeneousCochains Mu).iCycles 1 (cocyclesMap idG φ 1 z)).val 1 a) = _
  rw [mapped_integralCharacterCocycle_value p φ c 1 a, inv_one, one_mul]
  change (separableMuCoordinates K p hRoot).symm
    (separableMuCoordinates K p hRoot (c (Additive.ofMul a))) = _
  exact AddEquiv.symm_apply_apply _ _

/-- If a character represents the Kummer evaluation functional, its cup under the
primitive-root trace is exactly evaluation on the marked group element. -/
theorem modPH2TraceAtPrimitiveRoot_cup_eq_eval_of_kummerEval (hpK : (p : K) ≠ 0)
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) (a : Γabs) (w : H)
    (ha : ∀ x : Mu, (Mu).ρ a x = x)
    (hEval : ∀ y : continuousCohomology 1 Mu,
      primeCharacterKummerPairing K ⟨p, (Fact.out : p.Prime).pos⟩ hpK
        (integralCharacterClass w) y =
      kummerEvaluationFunctional K p
        (hζ.map_of_injective (f := algebraMap K (SeparableClosure K))
          (algebraMap K (SeparableClosure K)).injective) a ha y) :
    ∀ c : H, modPH2TraceAtPrimitiveRoot K p hpK hζ
      (continuousH1CupProductLifted (p := p) (G := Γabs) w c) = c (Additive.ofMul a) := by
  intro c
  have hCup := modPH2TraceAtPrimitiveRoot_cup_eq_kummerPairing K p hpK hζ w c
  let y : continuousCohomology 1 Mu :=
    ContinuousCohomology.map (ContinuousMonoidHom.id Γabs)
      (primitiveKummerTrivialIso K p hζ).hom 1 (integralCharacterClass c)
  exact hCup.trans ((hEval y).trans
    (kummerEvaluationFunctional_map_primitiveCharacter K p hζ a c ha))

end

end JannsenWingberg.Arithmetic
