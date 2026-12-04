/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.PadicValNat
public import Nyll.ValuedFieldTheory.LocalField.DiscreteValuationField.FieldUnitPowerIndexFormulas
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.PowerClassFiniteness

/-! # Actual local power-class cardinality at every prime-power exponent -/

@[expose] public section

open LocalFieldTheory LocalFieldTheory.DiscreteValuationField
open scoped ValuativeRel

noncomputable section

namespace JannsenWingberg.Arithmetic

variable (K : Type*) [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- A primitive p^s-th root and the actual residue characteristic give the
exact cardinality of field units modulo p^s-th powers. The exponent is kept
as a prime power throughout; no field structure on ZMod(p^s) is assumed. -/
theorem card_primePowerClasses_of_primitiveRoot (p : ℕ) [Fact p.Prime] (s : ℕ)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ s)) :
    let v := localIntegerValuation K
    let F := LocalField.ofWithZeroValuation v
    let : LocalField.MixedWithZeroValuationContext v := LocalField.mixedWithZeroValuationContext v
    F.residueCharacteristic = p →
      Nat.card (Kˣ ⧸ (powMonoidHom (p ^ s) : Kˣ →* Kˣ).range) =
        (p ^ s) ^ (Module.finrank ℚ_[F.residueCharacteristic] K + 2) := by
  intro v F ctx hPrime
  have hp : p.Prime := Fact.out
  let : NeZero (p ^ s) := ⟨pow_ne_zero s hp.ne_zero⟩
  let : Finite (Kˣ ⧸ (powMonoidHom (p ^ s) : Kˣ →* Kˣ).range) :=
    finite_nthPowerQuotient_of_natCast_ne_zero K (p ^ s)
      (Nat.cast_ne_zero.mpr (pow_ne_zero s hp.ne_zero))
  let d := Module.finrank ℚ_[F.residueCharacteristic] K
  obtain ⟨a, e⟩ := LocalField.chosenMixed_firstPrincipalUnitStructure_ofWithZeroValuation
    v (localIntegerValuation_surjective K)
  let U := CompleteDVF.higherPrincipalUnitGroup F.toCompleteDVF 1
  let A := ZMod (F.residueCharacteristic ^ a) × (Fin d → ℤ_[F.residueCharacteristic])
  let : NeZero (F.residueCharacteristic ^ a) :=
    ⟨pow_ne_zero _ F.residueCharacteristic_prime.ne_zero⟩
  let : Finite (A ⧸ nsmulAddSubgroup A (p ^ s)) := inferInstance
  let u : U ≃* Multiplicative A := by
    let valued : Valued K (WithZero (Multiplicative ℤ)) := Valued.mk' v
    let : TopologicalSpace K := valued.toTopologicalSpace
    exact e.symm.toMulEquiv
  let : Finite (U ⧸ (powMonoidHom (p ^ s) : U →* U).range) :=
    finite_nthPowerQuotient_of_mulEquiv U (Multiplicative A) (p ^ s) u
  have hIndex := LocalField.mixed_fieldIndex v (localIntegerValuation_surjective K) (n := p ^ s)
  change Nat.card (Kˣ ⧸ (powMonoidHom (p ^ s) : Kˣ →* Kˣ).range) =
    (p ^ s) * (Nat.card ((powMonoidHom (p ^ s) : Kˣ →* Kˣ).ker) *
      F.residueCharacteristic ^ (d * padicValNat F.residueCharacteristic (p ^ s))) at hIndex
  have hRoots : Nat.card ((powMonoidHom (p ^ s) : Kˣ →* Kˣ).ker) = p ^ s := by
    rw [← rootsOfUnity_eq_ker]
    exact hζ.card_rootsOfUnity
  have hVal : padicValNat F.residueCharacteristic (p ^ s) = s := by
    rw [hPrime, Nat.padicValNat_def, Nat.multiplicity_prime_pow]
  change Nat.card (Kˣ ⧸ (powMonoidHom (p ^ s) : Kˣ →* Kˣ).range) = (p ^ s) ^ (d + 2)
  rw [hIndex, hVal, hPrime, hRoots, Nat.mul_comm d s, pow_mul, pow_add, pow_two]
  ac_rfl

end JannsenWingberg.Arithmetic
