/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.CyclotomicMarking
public import Nyll.JannsenWingberg.Arithmetic.CyclotomicActionReduction
public import Nyll.JannsenWingberg.FiniteAlgebra.CyclicPrimePowerSubgroup
public import Nyll.JannsenWingberg.FiniteAlgebra.PrimePowerUnitKernels
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Index

/-! # The actual wild cyclotomic image over Qp at every finite level -/

public section

noncomputable section

namespace JannsenWingberg.CyclotomicMarking

open ArithmeticTame SchemeTheory

variable {p : ℕ} [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]

/-- The actual finite-root exponent agrees with the existing continuous
mod-p character. Both are identified by their action on the same root. -/
theorem padic_autToPow_eq_modCyclotomicCharacter {ζ : Ωp}
    (hζ : IsPrimitiveRoot ζ p) (g : Gal(Ωp/Kp)) :
    hζ.autToPow Kp g = padicModCyclotomicCharacter hζ g := by
  apply Units.ext
  apply ZMod.val_injective
  apply hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  exact (hζ.autToPow_spec Kp g).trans (padicModCyclotomicCharacter_spec hζ g)

/-- For odd p the image of the original wild inertia on the p^(n+1)-th
roots is the full kernel of reduction modulo p. The actual prime-square
nontriviality supplies the first nonzero quotient; cyclicity gives all levels. -/
theorem padicWild_image_primePowerAutToPow (hp2 : 2 < p)
    (Q : Ideal (normalizationCommAlgCat ℤ_[p] Ωp).carrier) [Q.IsMaximal]
    (n : ℕ) {ζ : Ωp} (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    (padicWildSubgroup p Q).map (hζ.autToPow Kp) =
      (ZMod.unitsMap (dvd_pow_self p (Nat.succ_ne_zero n))).ker := by
  have hp : p.Prime := Fact.out
  let W := (padicWildSubgroup p Q).map (hζ.autToPow Kp)
  let C := (ZMod.unitsMap (dvd_pow_self p (Nat.succ_ne_zero n))).ker
  change W = C
  obtain ⟨η₀, hη₀⟩ := exists_padic_primitiveRoot (p := p)
  have hsub : W ≤ C := by
    rintro _ ⟨g, hg, rfl⟩
    change ZMod.unitsMap (dvd_pow_self p (Nat.succ_ne_zero n))
      (hζ.autToPow Kp g) = 1
    rw [autToPow_unitsMap_of_dvd _ hζ hη₀ g,
      padic_autToPow_eq_modCyclotomicCharacter hη₀ g]
    exact MonoidHom.mem_ker.mp (padicWildSubgroup_le_modCyclotomicCharacter_ker Q hη₀ hg)
  have hcardC : Nat.card C = p ^ n := by
    have hsize := Subgroup.card_ker_mul_card_of_surjective
      (f := ZMod.unitsMap (dvd_pow_self p (Nat.succ_ne_zero n)))
      (ZMod.unitsMap_surjective (dvd_pow_self p (Nat.succ_ne_zero n)))
    rw [Nat.card_eq_fintype_card (α := (ZMod p)ˣ),
      Nat.card_eq_fintype_card (α := (ZMod (p ^ (n + 1)))ˣ),
      ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
      Nat.totient_prime hp, Nat.totient_prime_pow_succ hp n] at hsize
    exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) hsize
  cases n with
  | zero =>
    have hCbot : C = ⊥ := Subgroup.card_eq_one.mp (by simpa only [pow_zero] using hcardC)
    apply le_antisymm hsub
    rw [hCbot]
    exact bot_le
  | succ k =>
    have : IsCyclic (ZMod (p ^ (k + 1 + 1)))ˣ :=
      ZMod.isCyclic_units_of_prime_pow p hp (by omega) _
    let hdiv : p ^ 2 ∣ p ^ (k + 1 + 1) := Nat.pow_dvd_pow p (by omega)
    let D := (ZMod.unitsMap hdiv).ker
    have hcardD : Nat.card D = p ^ k := by
      simpa only [show 1 + 1 = (2 : ℕ) by decide] using
        ProCGroups.FiniteAlgebra.card_unitsMap_kernel_primePower p k 1
    let η := ζ ^ (p ^ k)
    have hfactor : p ^ (k + 1 + 1) = p ^ k * p ^ 2 := by
      simpa only [Nat.add_assoc] using pow_add p k 2
    have hη : IsPrimitiveRoot η (p ^ 2) := hζ.pow (pow_pos hp.pos _) hfactor
    have hnot : ¬ W ≤ D := by
      intro hWD
      apply not_mem_padicWild_fixedField_of_isPrimitiveRoot_prime_sq Q hη
      apply (IntermediateField.mem_fixedField_iff (padicWildSubgroup p Q) η).mpr
      intro g hg
      have hred : ZMod.unitsMap hdiv (hζ.autToPow Kp g) = 1 :=
        hWD ⟨g, hg, rfl⟩
      rw [autToPow_unitsMap_of_dvd hdiv hζ hη g] at hred
      have haction := hη.autToPow_spec Kp g
      rw [hred, Units.val_one,
        ZMod.val_one'' (Nat.one_lt_pow (by decide : (2 : ℕ) ≠ 0) hp.one_lt).ne',
        pow_one] at haction
      exact haction.symm
    exact ProCGroups.FiniteAlgebra.cyclic_prime_power_subgroup_eq_of_not_le
      hp W C D hcardC hcardD hsub hnot

end JannsenWingberg.CyclotomicMarking
