/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.PrimePowerCyclotomicImage
public import Nyll.JannsenWingberg.FiniteAlgebra.FiniteIndexImageBound
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Index

/-! # Actual wild cyclotomic images after a finite-index intersection -/

public section

namespace JannsenWingberg.CyclotomicMarking

open ArithmeticTame SchemeTheory

variable {p : ℕ} [Fact p.Prime]

local notation "Kp" => ℚ_[p]
local notation "Ωp" => SeparableClosure ℚ_[p]

/-- Intersecting the original p-adic wild subgroup with any finite-index
subgroup retains an unbounded finite cyclotomic image. No normality of the
finite-index subgroup is used. -/
theorem padicWild_intersection_primePower_image_bound (hp2 : 2 < p)
    (Q : Ideal (normalizationCommAlgCat ℤ_[p] Ωp).carrier) [Q.IsMaximal]
    (U : Subgroup Gal(Ωp/Kp)) (hU : U.index ≠ 0)
    (n : ℕ) {ζ : Ωp} (hζ : IsPrimitiveRoot ζ (p ^ (n + 1))) :
    p ^ n ≤ U.index * Nat.card
      (((padicWildSubgroup p Q) ⊓ U).map (hζ.autToPow Kp)) := by
  have hp : p.Prime := Fact.out
  let f := ZMod.unitsMap (dvd_pow_self p (Nat.succ_ne_zero n))
  have hsize := Subgroup.card_ker_mul_card_of_surjective
    (f := f) (ZMod.unitsMap_surjective (dvd_pow_self p (Nat.succ_ne_zero n)))
  rw [Nat.card_eq_fintype_card (α := (ZMod p)ˣ),
    Nat.card_eq_fintype_card (α := (ZMod (p ^ (n + 1)))ˣ),
    ZMod.card_units_eq_totient, ZMod.card_units_eq_totient,
    Nat.totient_prime hp, Nat.totient_prime_pow_succ hp n] at hsize
  have hc : Nat.card f.ker = p ^ n :=
    Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hp.one_lt) hsize
  calc
    p ^ n = Nat.card ((padicWildSubgroup p Q).map (hζ.autToPow Kp)) := by
      rw [padicWild_image_primePowerAutToPow hp2 Q n hζ]
      exact hc.symm
    _ ≤ U.index * Nat.card (((padicWildSubgroup p Q) ⊓ U).map (hζ.autToPow Kp)) :=
      ProCGroups.FiniteAlgebra.card_map_le_index_mul_card_map_inf _ U hU _

end JannsenWingberg.CyclotomicMarking
