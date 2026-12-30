/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PrincipalUnitCup
public import Nyll.JannsenWingberg.Arithmetic.PrimitiveKummerCharacter
public import Nyll.ClassFieldTheory.Definitions.HilbertSymbols.PowerClass

/-! # Cup orthogonality on the images of two principal-unit depths -/

public section

open ClassFieldTheory ClassFieldTheory.Brauer ClassFieldTower.Cohomology ClassFieldTower.ProP
open LocalFieldTheory DiscreteValuationField.LocalField
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

universe u

attribute [local instance] separableAbsoluteGalois_locallyCompact

variable {F : Type u} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {q : ℕ+} [Fact (q : ℕ).Prime]

local notation "Γ" => Gal(SeparableClosure F/F)
local notation "W" => Additive (PowerClassGroup F q)
local notation "H" => ContinuousH1ZMod (p := (q : ℕ)) (G := Γ)

/-- The two images of principal-unit depths are cup-orthogonal under their actual
Kummer characters when the sum of depths lies strictly above the cutoff. -/
theorem cup_eq_zero_of_principalUnitPowerClasses
    (hq2 : (q : ℕ) ≠ 2) {ζ : F} (hζ : IsPrimitiveRoot ζ (q : ℕ))
    (hRes : (q : ℕ) = (ofWithZeroValuation (localIntegerValuation F)).residueCharacteristic)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hDepth : (q : ℕ) * (ramificationIndexOfWithZeroValuation (localIntegerValuation F) /
      ((q : ℕ) - 1)) + 1 ≤ i + j)
    (r : W → H)
    (hr : ∀ a : Fˣ, primitiveKummerClassOfCharacter F (q : ℕ) hζ
      (r (Additive.ofMul (powerClass F q a))) = separableKummerH1Class F q
        (Nat.cast_ne_zero.mpr (Fact.out : (q : ℕ).Prime).ne_zero) a)
    (x y : W)
    (hx : x.toMul ∈ (fieldPrincipalUnits F i).map (powerClass F q))
    (hy : y.toMul ∈ (fieldPrincipalUnits F j).map (powerClass F q)) :
    continuousH1CupProductLifted (p := (q : ℕ)) (G := Γ) (r x) (r y) = 0 := by
  obtain ⟨u, hu, hux⟩ := hx
  obtain ⟨v, hv, hvy⟩ := hy
  rw [show x = Additive.ofMul (powerClass F q u) from congrArg Additive.ofMul hux.symm,
    show y = Additive.ofMul (powerClass F q v) from congrArg Additive.ofMul hvy.symm]
  exact continuousH1CupProductLifted_eq_zero_of_principalUnits hq2 hζ hRes hj hi
    (hDepth.trans_eq (Nat.add_comm i j)) hv hu _ _ (hr u) (hr v)

end JannsenWingberg.Arithmetic
