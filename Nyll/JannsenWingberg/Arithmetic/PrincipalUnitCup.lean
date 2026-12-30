/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.HilbertCupComparison
public import Nyll.JannsenWingberg.Arithmetic.DeepUnitOrthogonality

/-! # Cup orthogonality of principal units above the local depth cutoff -/

public section

open CategoryTheory ClassFieldTheory.Brauer ClassFieldTower.Cohomology ClassFieldTower.ProP
open ContinuousCohomology KummerTheory LocalFieldTheory DiscreteValuationField.LocalField
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

universe u

attribute [local instance] separableAbsoluteGalois_locallyCompact

variable {K : Type u} [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {p : ℕ} [Fact p.Prime]

local notation "Γ" => Gal(SeparableClosure K/K)
local notation "H" => ContinuousH1ZMod (p := p) (G := Γ)

/-- The actual cup of Kummer characters of principal units vanishes when their
depths sum to at least one more than the normalized cyclotomic cutoff. -/
theorem continuousH1CupProductLifted_eq_zero_of_principalUnits
    (hp2 : p ≠ 2) {ζ : K} (hζ : IsPrimitiveRoot ζ p)
    (hRes : p = (ofWithZeroValuation (localIntegerValuation K)).residueCharacteristic)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hDepth : p * (ramificationIndexOfWithZeroValuation (localIntegerValuation K) /
      (p - 1)) + 1 ≤ i + j)
    {a b : Kˣ} (ha : a ∈ fieldPrincipalUnits K i) (hb : b ∈ fieldPrincipalUnits K j)
    (w v : H)
    (hw : ContinuousCohomology.map (ContinuousMonoidHom.id Γ)
      (primitiveKummerTrivialIso K p hζ).hom 1 (integralCharacterClass w) =
      separableKummerH1Class K ⟨p, (Fact.out : p.Prime).pos⟩
        (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) b)
    (hv : ContinuousCohomology.map (ContinuousMonoidHom.id Γ)
      (primitiveKummerTrivialIso K p hζ).hom 1 (integralCharacterClass v) =
      separableKummerH1Class K ⟨p, (Fact.out : p.Prime).pos⟩
        (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) a) :
    continuousH1CupProductLifted (p := p) (G := Γ) w v = 0 := by
  have hp : p.Prime := Fact.out
  let n : ℕ+ := ⟨p, hp.pos⟩
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let hμ : (primitiveRoots p K).Nonempty := ⟨ζ, (mem_primitiveRoots hp.pos).mpr hζ⟩
  have hSymbol := ClassFieldTheory.localHilbertSymbol_eq_one_of_principalUnit_sum_depths
    (K := K) n (hp.odd_of_ne_two hp2) hμ hRes hi hj hDepth ha hb
  let tr := modPH2TraceAtPrimitiveRoot K p hpK hζ
  apply tr.injective
  rw [map_zero]
  exact (modPH2TraceAtPrimitiveRoot_cup_eq_zero_iff_localHilbertSymbol
    K p hpK hζ a b w v hw hv).mpr hSymbol

end JannsenWingberg.Arithmetic
