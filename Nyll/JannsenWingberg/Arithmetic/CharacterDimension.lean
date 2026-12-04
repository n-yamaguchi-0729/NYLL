/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Nyll.SawinTotallyRealTowers.UnramifiedProPRelationRank.Kummer.AbsoluteKummerH1Linear
public import Nyll.ValuedFieldTheory.LocalField.DiscreteValuationField.FieldUnitPowerIndexFormulas
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.PowerClassFiniteness

/-!
# The mod-p character count of a local field with a primitive root

Kummer theory identifies the actual continuous characters with field power classes. The
mixed-characteristic index of the power subgroup gives their cardinality and dimension,
as in §10 of `padic_AbsoluteGalois_Simplification.tex`.
-/

@[expose] public section

open LocalFieldTheory LocalFieldTheory.DiscreteValuationField
open ClassFieldTower.Martinet.Shafarevich
open scoped ValuativeRel

noncomputable section

namespace JannsenWingberg.Arithmetic

variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- The field power-class count at the residue prime of the canonical local valuation. -/
theorem card_powerClasses_of_primitiveRoot (p : ℕ) [Fact p.Prime]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    let v := localIntegerValuation K
    let F := LocalField.ofWithZeroValuation v
    let : LocalField.MixedWithZeroValuationContext v := LocalField.mixedWithZeroValuationContext v
    F.residueCharacteristic = p →
      Nat.card (Kˣ ⧸ (powMonoidHom p : Kˣ →* Kˣ).range) =
        p ^ (Module.finrank ℚ_[F.residueCharacteristic] K + 2) := by
  intro v F ctx hPrime
  have hp : p.Prime := Fact.out
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Finite (Kˣ ⧸ (powMonoidHom p : Kˣ →* Kˣ).range) :=
    finite_nthPowerQuotient_of_natCast_ne_zero K p (Nat.cast_ne_zero.mpr hp.ne_zero)
  let d := Module.finrank ℚ_[F.residueCharacteristic] K
  obtain ⟨a, e⟩ := LocalField.chosenMixed_firstPrincipalUnitStructure_ofWithZeroValuation
    v (localIntegerValuation_surjective K)
  let U := CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF 1
  let A := ZMod (F.residueCharacteristic ^ a) × (Fin d → ℤ_[F.residueCharacteristic])
  let : NeZero (F.residueCharacteristic ^ a) :=
    ⟨pow_ne_zero _ F.residueCharacteristic_prime.ne_zero⟩
  let : Finite (A ⧸ nsmulAddSubgroup A p) := inferInstance
  let u : U ≃* Multiplicative A := by
    let valued : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    let : TopologicalSpace K := valued.toTopologicalSpace
    exact e.symm.toMulEquiv
  let : Finite (U ⧸ (powMonoidHom p : U →* U).range) :=
    finite_nthPowerQuotient_of_mulEquiv U (Multiplicative A) p u
  have hIndex := LocalField.mixed_fieldIndex v (localIntegerValuation_surjective K) (n := p)
  change Nat.card (Kˣ ⧸ (powMonoidHom p : Kˣ →* Kˣ).range) =
    p * (Nat.card ((powMonoidHom p : Kˣ →* Kˣ).ker) *
      F.residueCharacteristic ^ (d * padicValNat F.residueCharacteristic p)) at hIndex
  have hRoots : Nat.card ((powMonoidHom p : Kˣ →* Kˣ).ker) = p := by
    rw [← rootsOfUnity_eq_ker]
    exact hζ.card_rootsOfUnity
  have hVal : padicValNat F.residueCharacteristic p = 1 := by
    rw [hPrime, Nat.padicValNat_def]
    exact Nat.Prime.multiplicity_self
  change Nat.card (Kˣ ⧸ (powMonoidHom p : Kˣ →* Kˣ).range) = p ^ (d + 2)
  rw [hIndex, hVal, hPrime, hRoots, mul_one, pow_add, pow_two]
  ac_rfl

/-- The mod-`p` characters have dimension the canonical `ℚ_p` degree plus two. -/
theorem finrank_absoluteCharacters_of_primitiveRoot (p : ℕ) [Fact p.Prime]
    {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    let v := localIntegerValuation K
    let F := LocalField.ofWithZeroValuation v
    let : LocalField.MixedWithZeroValuationContext v := LocalField.mixedWithZeroValuationContext v
    F.residueCharacteristic = p →
      Module.finrank (ZMod p) (absoluteContinuousZModCharacterModP K p) =
        Module.finrank ℚ_[F.residueCharacteristic] K + 2 := by
  intro v F ctx hPrime
  have hp : p.Prime := Fact.out
  let e := absoluteKummerContinuousZModCharacterLinearEquiv K p
    ⟨ζ, (mem_primitiveRoots hp.pos).2 hζ⟩
  have hFinitePower : Finite (absolutePowerClassModP K p) :=
    finite_nthPowerQuotient_of_natCast_ne_zero K p (Nat.cast_ne_zero.mpr hp.ne_zero)
  let : Finite (absoluteContinuousZModCharacterModP K p) := Finite.of_equiv _ e.toEquiv
  let : Module.Finite (ZMod p) (absoluteContinuousZModCharacterModP K p) :=
    Module.Finite.of_finite
  have hCard := Module.natCard_eq_pow_finrank (K := ZMod p)
    (V := absoluteContinuousZModCharacterModP K p)
  rw [Nat.card_zmod] at hCard
  have hPower := card_powerClasses_of_primitiveRoot K p hζ hPrime
  exact Nat.pow_right_injective hp.two_le (hCard.symm.trans
    ((Nat.card_congr e.symm.toEquiv).trans hPower))

end JannsenWingberg.Arithmetic
