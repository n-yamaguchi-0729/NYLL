/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.CyclotomicActionReduction
public import Nyll.JannsenWingberg.FiniteAlgebra.CyclicPrimePowerSubgroup
public import Nyll.JannsenWingberg.FiniteAlgebra.PrimePowerUnitKernelExponents
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-! # Every higher finite cyclotomic image from the actual first nonfixed level -/

public section

namespace JannsenWingberg.CyclotomicMarking

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {p : ℕ} [Fact p.Prime]

/-- If the subgroup fixes the p^s-th roots and moves a primitive root at the
next level, then its image on every higher primitive-root level is exactly
the kernel of reduction modulo p^s. The primitive roots need not be coherent. -/
theorem image_primePowerAutToPow_eq_kernel_of_fixed_depth (hp2 : 2 < p)
    (H : Subgroup (L ≃ₐ[K] L)) (s n : ℕ) (hs : 0 < s) (hsn : s + 1 ≤ n)
    (hFixed : ∀ η : L, IsPrimitiveRoot η (p ^ s) → ∀ g ∈ H, g η = η)
    (hMoved : ∃ η : L, IsPrimitiveRoot η (p ^ (s + 1)) ∧ ∃ g ∈ H, g η ≠ η)
    {ζ : L} (hζ : IsPrimitiveRoot ζ (p ^ n)) :
    H.map (hζ.autToPow K) =
      (ZMod.unitsMap (Nat.pow_dvd_pow p (Nat.le_trans (Nat.le_succ s) hsn))).ker := by
  have hp : p.Prime := Fact.out
  let hDivC := Nat.pow_dvd_pow p (Nat.le_trans (Nat.le_succ s) hsn)
  let hDivD := Nat.pow_dvd_pow p hsn
  let W := H.map (hζ.autToPow K)
  let C := (ZMod.unitsMap hDivC).ker
  let D := (ZMod.unitsMap hDivD).ker
  let k := n - (s + 1)
  change W = C
  have : IsCyclic (ZMod (p ^ n))ˣ := ZMod.isCyclic_units_of_prime_pow p hp (by omega) n
  have hCardC : Nat.card C = p ^ (k + 1) :=
    (ProCGroups.FiniteAlgebra.card_unitsMap_kernel_of_positive_exponents p n s hs
      (Nat.le_trans (Nat.le_succ s) hsn)).trans
        (congrArg (fun j : ℕ => p ^ j) (by dsimp only [k]; omega))
  have hCardD : Nat.card D = p ^ k :=
    ProCGroups.FiniteAlgebra.card_unitsMap_kernel_of_positive_exponents p n (s + 1)
      (Nat.succ_pos s) hsn
  obtain ⟨η, hη, g₀, hg₀, hmove⟩ := hMoved
  have hξ : IsPrimitiveRoot (η ^ p) (p ^ s) :=
    IsPrimitiveRoot.pow (pow_pos hp.pos _) hη (pow_succ' p s)
  have hFixAction (g : L ≃ₐ[K] L) (hg : g ∈ H) : hξ.autToPow K g = 1 := by
    apply Units.ext
    apply ZMod.val_injective
    apply hξ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
    rw [Units.val_one, ZMod.val_one'' (Nat.one_lt_pow hs.ne' hp.one_lt).ne', pow_one]
    exact (hξ.autToPow_spec K g).trans (hFixed _ hξ g hg)
  have hSub : W ≤ C := by
    rintro _ ⟨g, hg, rfl⟩
    change ZMod.unitsMap hDivC (hζ.autToPow K g) = 1
    rw [autToPow_unitsMap_of_dvd hDivC hζ hξ g]
    exact hFixAction g hg
  have hNot : ¬ W ≤ D := by
    intro hWD
    have hred : ZMod.unitsMap hDivD (hζ.autToPow K g₀) = 1 := hWD ⟨g₀, hg₀, rfl⟩
    rw [autToPow_unitsMap_of_dvd hDivD hζ hη g₀] at hred
    have hAction := hη.autToPow_spec K g₀
    rw [hred, Units.val_one,
      ZMod.val_one'' (Nat.one_lt_pow (Nat.succ_ne_zero s) hp.one_lt).ne', pow_one] at hAction
    exact hmove hAction.symm
  exact ProCGroups.FiniteAlgebra.cyclic_prime_power_subgroup_eq_of_not_le
    hp W C D hCardC hCardD hSub hNot

end JannsenWingberg.CyclotomicMarking
