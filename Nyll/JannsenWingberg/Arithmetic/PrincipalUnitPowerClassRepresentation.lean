/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RepresentationTheory.Subrepresentation
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Kummer.SmallHilbertPairingTransport
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.ClassFormation.Valuation
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.StandardOpenSubgroups
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.CoprimeValueTerm

/-! # The original Galois action on the principal-unit power classes -/

@[expose] public section

namespace ClassFieldTheory

section PowerClasses

variable (K L : Type*) [Field K] [Field L] [Algebra K L] (p : ℕ+)

/-- Each class in the original power-class group is killed by its coefficient exponent. -/
theorem powerClassGroup_pow_eq_one (x : PowerClassGroup L p) : x ^ (p : ℕ) = 1 := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective
    ((powMonoidHom (p : ℕ) : Lˣ →* Lˣ).range) x
  change (powerClass L p u) ^ (p : ℕ) = 1
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff (N := (powMonoidHom (p : ℕ) : Lˣ →* Lˣ).range) _).mpr
    ⟨u, rfl⟩

/-- Scalar multiplication furnished by the exponent of the original power-class group. -/
@[instance_reducible]
def powerClassZModModule : Module (ZMod (p : ℕ)) (Additive (PowerClassGroup L p)) :=
  AddCommGroup.zmodModule fun x => powerClassGroup_pow_eq_one L p x.toMul

/-- The Galois action on the original power classes, by application to representatives. -/
@[instance_reducible]
noncomputable def powerClassGaloisAction : MulDistribMulAction Gal(L/K) (PowerClassGroup L p) where
  smul σ x := powerClassGroupEquivOfRingEquiv σ.toRingEquiv p x
  one_smul x := by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective
      ((powMonoidHom (p : ℕ) : Lˣ →* Lˣ).range) x
    change powerClassGroupEquivOfRingEquiv (1 : Gal(L/K)).toRingEquiv p
      (powerClass L p u) = powerClass L p u
    rw [powerClassGroupEquivOfRingEquiv_powerClass]
    rfl
  mul_smul σ τ x := by
    obtain ⟨u, rfl⟩ := QuotientGroup.mk'_surjective
      ((powMonoidHom (p : ℕ) : Lˣ →* Lˣ).range) x
    change powerClassGroupEquivOfRingEquiv (σ * τ).toRingEquiv p (powerClass L p u) =
      powerClassGroupEquivOfRingEquiv σ.toRingEquiv p
        (powerClassGroupEquivOfRingEquiv τ.toRingEquiv p (powerClass L p u))
    rw [powerClassGroupEquivOfRingEquiv_powerClass, powerClassGroupEquivOfRingEquiv_powerClass,
      powerClassGroupEquivOfRingEquiv_powerClass]
    rfl
  smul_one σ := map_one (powerClassGroupEquivOfRingEquiv σ.toRingEquiv p)
  smul_mul σ := map_mul (powerClassGroupEquivOfRingEquiv σ.toRingEquiv p)

/-- The original Galois action on power classes viewed over the coefficient ring. -/
noncomputable def powerClassRepresentation :
    letI := powerClassZModModule L p
    Representation (ZMod (p : ℕ)) Gal(L/K) (Additive (PowerClassGroup L p)) := by
  letI := powerClassZModModule L p
  letI := powerClassGaloisAction K L p
  exact Representation.overZMod (p : ℕ)
    (Representation.ofMulDistribMulAction Gal(L/K) (PowerClassGroup L p))

/-- The power-class representation applies a Galois element to the original unit. -/
theorem powerClassRepresentation_apply (σ : Gal(L/K)) (u : Lˣ) :
    powerClassRepresentation K L p σ (Additive.ofMul (powerClass L p u)) =
      Additive.ofMul (powerClass L p (Units.mapEquiv σ.toRingEquiv.toMulEquiv u)) :=
  congrArg Additive.ofMul (powerClassGroupEquivOfRingEquiv_powerClass σ.toRingEquiv p u)

end PowerClasses

open LocalClassFieldTheory LocalFieldTheory LocalFieldTheory.IsNonarchimedeanLocalField
open scoped ValuativeRel

universe u

variable (K L : Type u) [Field K] [Field L] [Algebra K L] (p : ℕ+)
  [ValuativeRel K] [ValuativeRel L]
  [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
  [IsIntegralClosure 𝒪[L] 𝒪[K] L]

/-- The image of the original principal units in the power classes is a subrepresentation. -/
noncomputable def principalUnitPowerClassSubrepresentation (i : ℕ) :
    letI := powerClassZModModule L p
    Subrepresentation (powerClassRepresentation K L p) := by
  letI := powerClassZModModule L p
  letI := galoisGroupIntegerUnitsMulDistribMulActionOfIsIntegralClosure K L
  refine ⟨AddSubgroup.toZModSubmodule (p : ℕ)
    ((fieldPrincipalUnits L i).map (powerClass L p)).toAddSubgroup, ?_⟩
  rintro σ _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  let r := galoisGroupIntegerRingEquivOfIsIntegralClosure K L σ
  let w := Units.mapEquiv r.toMulEquiv u
  have hw : w ∈ principalUnits L i := by
    rw [← principalUnits_map_ringEquiv L L r i]
    exact ⟨u, hu, rfl⟩
  have he : integerUnitsToFieldUnits L w =
      Units.mapEquiv σ.toRingEquiv.toMulEquiv (integerUnitsToFieldUnits L u) :=
    integerUnitsToFieldUnits_galoisGroup_equivariant K L σ u
  change (powerClassRepresentation K L p σ
    (Additive.ofMul (powerClass L p (integerUnitsToFieldUnits L u)))).toMul ∈
      (fieldPrincipalUnits L i).map (powerClass L p)
  rw [powerClassRepresentation_apply, ← he]
  exact ⟨integerUnitsToFieldUnits L w, ⟨w, hw, rfl⟩, rfl⟩

end ClassFieldTheory
