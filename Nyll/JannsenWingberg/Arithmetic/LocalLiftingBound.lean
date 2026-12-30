/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.ZMod
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalEulerCharacteristic
public import Nyll.JannsenWingberg.Lifting.FiniteMarkedLifts

/-! # The local crossed-homomorphism bound

For an actual finite elementary abelian coefficient group, local Tate duality bounds degree-two
cohomology by the coefficient order. The local Euler characteristic then bounds the set of
continuous crossed homomorphisms appearing in a marked finite lifting problem. This is the local
application of the counting argument in §11 of `padic_AbsoluteGalois_Simplification.tex`.
-/

public section

noncomputable section

open CategoryTheory ClassFieldTheory.Brauer ContinuousCohomology LocalFieldTheory TopRep
open LocalFieldTheory.DiscreteValuationField LocalFieldTheory.IsNonarchimedeanLocalField
open scoped ValuativeRel

namespace JannsenWingberg.Arithmetic

universe u

private theorem card_addHom_zmod_prime (p : ℕ) [Fact p.Prime]
    (V : Type u) [AddCommGroup V] [Finite V] (hV : ∀ v : V, p • v = 0) :
    Nat.card (V →+ ZMod p) = Nat.card V := by
  let : Module (ZMod p) V := AddCommGroup.zmodModule hV
  let : Module.Finite (ZMod p) V := Module.Finite.of_finite
  calc
    Nat.card (V →+ ZMod p) = Nat.card (Module.Dual (ZMod p) V) :=
      Nat.card_congr (AddMonoidHom.toZModLinearMapEquiv p).toEquiv
    _ = Nat.card V := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Subspace.dual_finrank_eq,
        ← Module.natCard_eq_pow_finrank (K := ZMod p) (V := V)]

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K]

local notation "G" => Gal(SeparableClosure K/K)

attribute [local instance] separableAbsoluteGalois_locallyCompact

/-- The degree-two group for finite elementary abelian coefficients has order at most that of
its coefficients, by the actual local Tate pairing. -/
theorem card_localH2_le_card_prime_coefficients (p : ℕ) [Fact p.Prime]
    (A : TopRep.{u} ℤ G) [Finite A] [DiscreteTopology A]
    (hA : Continuous (fun ga : G × A => A.ρ ga.1 ga.2)) (hpA : ∀ a : A, p • a = 0) :
    Nat.card (continuousCohomology 2 A) ≤ Nat.card A := by
  have hp : p.Prime := Fact.out
  let n : ℕ+ := ⟨p, hp.pos⟩
  have hn : ((n : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let M := separableMuTopRep K n
  let D := discreteLinearDual A M
  let V := continuousCohomology 0 D
  have hM : Finite M := separableMuTopRep_finite K n hn
  have hD : Finite D := discreteLinearDual_finite A M
  let e₀ : V ≃ D.ρ.invariants := Equiv.ofBijective (zeroIso D).hom
    (ConcreteCategory.bijective_of_isIso (zeroIso D).hom)
  let j : V → D := fun a => (e₀ a).val
  have hj : Function.Injective j := Subtype.val_injective.comp e₀.injective
  have hV : Finite V := Finite.of_injective j hj
  have hpV (v : V) : p • v = 0 :=
    nsmul_continuousCohomology_eq_zero_of_coefficients D n
      (separableMu_dual_nsmul_eq_zero K n A) 0 v
  have hT := (localTatePairingAdjoints_bijective K n A hn hA hpA).2.2
  calc
    Nat.card (continuousCohomology 2 A) = Nat.card (V →+ ZMod p) :=
      Nat.card_congr (Equiv.ofBijective (localTatePairingTwoAdjoint K n A hn) hT)
    _ = Nat.card V := card_addHom_zmod_prime p V hpV
    _ ≤ Nat.card D := Nat.card_le_card_of_injective j hj
    _ = Nat.card A := separableMu_dual_card K n hn A hpA

/-- The finite elementary abelian coefficient bound that controls the fibers of a marked lifting
problem over the absolute Galois group of a characteristic-zero local field. -/
theorem finite_local_crossedHom_and_card_le (A : TopRep.{u} ℤ G) [Finite A]
    [DiscreteTopology A] (hA : Continuous (fun ga : G × A => A.ρ ga.1 ga.2)) :
    let v := localIntegerValuation K
    let F := LocalField.ofWithZeroValuation v
    let : LocalField.MixedWithZeroValuationContext v := LocalField.mixedWithZeroValuationContext v
    let p := F.residueCharacteristic
    (∀ a : A, p • a = 0) →
      Finite (CrossedHom A) ∧ Nat.card (CrossedHom A) ≤
        Nat.card A ^ (Module.finrank ℚ_[p] K + 2) := by
  intro v F context p hpA
  have hp : p.Prime := F.residueCharacteristic_prime
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hH₁ : Finite (continuousCohomology 1 A) :=
    finite_localIntegralCohomology_lt_three_of_exponent K A hA p hpK hpA 1 (by decide)
  let d := Module.finrank ℚ_[p] K
  have hEuler := card_localH1 K A hA
  change Nat.card (continuousCohomology 1 A) = Nat.card (continuousCohomology 0 A) *
    Nat.card (continuousCohomology 2 A) * p ^ (d * padicValNat p (Nat.card A)) at hEuler
  let : Module (ZMod p) A := AddCommGroup.zmodModule hpA
  let : Fintype A := Fintype.ofFinite A
  have hcard : Nat.card A = p ^ Module.finrank (ZMod p) A := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
  have hweight : p ^ (d * padicValNat p (Nat.card A)) = Nat.card A ^ d := by
    rw [Nat.padicValNat_def, hcard, Nat.multiplicity_prime_pow, ← pow_mul, Nat.mul_comm d]
  rw [hweight] at hEuler
  exact finite_crossedHom_and_card_le_of_euler A d hA hEuler
    (card_localH2_le_card_prime_coefficients K p A hA hpA)

/-- The fixed-marking lifts of the actual local absolute Galois group through a finite
residue-characteristic group kernel form a finite set with the uniform local bound. -/
theorem finite_local_markedLift_and_card_le {H D : Type u}
    [Group H] [TopologicalSpace H] [DiscreteTopology H] [Finite H]
    [Group D] [TopologicalSpace D] (ρ : H →ₜ* D) (marking : G →ₜ* D) :
    let v := localIntegerValuation K
    let F := LocalField.ofWithZeroValuation v
    let : LocalField.MixedWithZeroValuationContext v := LocalField.mixedWithZeroValuationContext v
    let p := F.residueCharacteristic
    IsPGroup p ρ.toMonoidHom.ker → Finite (MarkedLift ρ marking) ∧
      Nat.card (MarkedLift ρ marking) ≤ Nat.card ρ.toMonoidHom.ker ^
        (Module.finrank ℚ_[p] K + 2) := by
  intro v F context p hP
  exact finite_markedLift_and_card_le_of_crossedHom p (Module.finrank ℚ_[p] K + 2)
    (fun A _ _ hA hAp => finite_local_crossedHom_and_card_le K A hA hAp)
    ρ marking hP

end JannsenWingberg.Arithmetic
