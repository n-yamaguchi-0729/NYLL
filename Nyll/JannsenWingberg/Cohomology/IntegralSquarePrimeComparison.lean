/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.IntegralSquareCoefficients
public import Nyll.JannsenWingberg.Cohomology.ModPBockstein

/-! # Comparison with the original cyclic square maps at a prime exponent -/

public section

namespace JannsenWingberg

variable (n : ℕ+) [Fact (Nat.Prime (n : ℕ))]

/-- At a prime the positive-exponent inclusion is the original inclusion. -/
theorem integralSquareInclusion_prime :
    integralSquareInclusion n = modPSquareInclusion (n : ℕ) := by
  have hOne : integralSquareInclusion n 1 = modPSquareInclusion (n : ℕ) 1 := by
    have h := (integralSquareInclusion_natCast n 1).trans
      (modPSquareInclusion_natCast (n : ℕ) 1).symm
    simpa only [Nat.cast_one] using h
  apply AddMonoidHom.ext
  intro a
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective a
  have hCast : (k : ZMod (n : ℕ)) = k • (1 : ZMod (n : ℕ)) := by
    rw [zsmul_eq_mul, mul_one]
  calc
    _ = integralSquareInclusion n (k • (1 : ZMod (n : ℕ))) :=
      congrArg (integralSquareInclusion n) hCast
    _ = k • integralSquareInclusion n 1 := map_zsmul (integralSquareInclusion n) k 1
    _ = k • modPSquareInclusion (n : ℕ) 1 :=
      congrArg (fun x : ZMod ((n : ℕ) ^ 2) => k • x) hOne
    _ = modPSquareInclusion (n : ℕ) (k • (1 : ZMod (n : ℕ))) :=
      (map_zsmul (modPSquareInclusion (n : ℕ)) k 1).symm
    _ = _ := congrArg (modPSquareInclusion (n : ℕ)) hCast.symm

/-- At a prime the positive-exponent reduction is the original reduction. -/
theorem integralSquareReduction_prime :
    integralSquareReduction n = modPSquareReduction (n : ℕ) := rfl

/-- At a prime the positive-exponent carry is the original carry. -/
theorem integralSquareCarry_prime (a b : ZMod (n : ℕ)) :
    integralSquareCarry n a b = modPSquareCarry (n : ℕ) a b := by
  have hMap : integralSquareInclusion n = modPSquareInclusion (n : ℕ) :=
    integralSquareInclusion_prime n
  apply integralSquareInclusion_injective n
  have hLeft := integralSquareInclusion_carry n a b
  have hRight := (DFunLike.congr_fun hMap (modPSquareCarry (n : ℕ) a b)).trans
    (modPSquareInclusion_carry (n : ℕ) a b)
  exact hLeft.trans hRight.symm

end JannsenWingberg
