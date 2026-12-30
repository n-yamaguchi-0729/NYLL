/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.Definitions.HilbertSymbols.HilbertPairingLaws
import Mathlib.Tactic.Abel

/-! # The Steinberg identity for a pair of principal units -/

public section

namespace ClassFieldTheory.HilbertPairing

variable {K : Type*} [Field K] {n : ℕ+}

/-- For odd exponent, the symbol of two units (x=1+a) and (y=1+b) can be
evaluated with first argument (xy/(1+a+b)), provided (b) and (1+a+b)
are nonzero. This is the algebraic step of the deep principal-unit vanishing. -/
theorem symbol_of_principal_units (B : HilbertPairing K n) (hn : Odd (n : ℕ))
    (hSt : B.IsSteinberg) (hSkew : B.IsSkewSymmetric)
    (hAlt : ∀ u : PowerClassGroup K n, B u u = 1)
    (x y b d : Kˣ) (hy : (y : K) = 1 + (b : K)) (hd : (d : K) = (x : K) + (b : K)) :
    B.symbol x y = B.symbol (x * y / d) (b / x) := by
  let s (a c : Kˣ) := Additive.ofMul (B.symbol a c)
  have hDivLeft (a a' c : Kˣ) : s (a / a') c = s a c - s a' c := by
    change Additive.ofMul (B (powerClass K n (a / a')) (powerClass K n c)) = _
    rw [map_div, map_div, MonoidHom.div_apply]
    rfl
  have hMulLeft (a a' c : Kˣ) : s (a * a') c = s a c + s a' c := by
    change Additive.ofMul (B (powerClass K n (a * a')) (powerClass K n c)) = _
    rw [map_mul, map_mul, MonoidHom.mul_apply]
    rfl
  have hDivRight (a c c' : Kˣ) : s a (c / c') = s a c - s a c' := by
    change Additive.ofMul (B (powerClass K n a) (powerClass K n (c / c'))) = _
    rw [map_div, map_div]
    rfl
  have hSkew' (a c : Kˣ) : s a c = -s c a := hSkew (powerClass K n a) (powerClass K n c)
  have hAlt' (a : Kˣ) : s a a = 0 := hAlt (powerClass K n a)
  have hd' : 1 - ((x / d : Kˣ) : K) = ((b / d : Kˣ) : K) := by
    simp only [Units.val_div_eq_div_val]
    apply (eq_div_iff (Units.ne_zero d)).mpr
    rw [sub_mul, one_mul, div_mul_cancel₀ _ (Units.ne_zero d), hd, add_sub_cancel_left]
  have hXd : s (x / d) (b / d) = 0 := by
    have hx := hSt (x / d) (hd'.symm ▸ Units.ne_zero (b / d))
    have he : Units.mk0 _ (hd'.symm ▸ Units.ne_zero (b / d)) = b / d := Units.ext hd'
    rw [he] at hx
    exact hx
  have hminus : powerClass K n (-1 : Kˣ) = 1 := by
    change (QuotientGroup.mk' ((powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range)) (-1) = 1
    exact (QuotientGroup.eq_one_iff (N := (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range) _).mpr
      ⟨-1, hn.neg_one_pow⟩
  have hy' : 1 - (y : K) = (-b : Kˣ) := by
    rw [hy, Units.val_neg]
    abel
  have hyb : s y b = 0 := by
    have hy₀ := hSt y (hy'.symm ▸ Units.ne_zero (-b))
    have he : Units.mk0 _ (hy'.symm ▸ Units.ne_zero (-b)) = -b := Units.ext hy'
    rw [he] at hy₀
    change (B (powerClass K n y)) (powerClass K n (-b)) = 1 at hy₀
    rw [← neg_one_mul, map_mul, hminus, one_mul] at hy₀
    exact hy₀
  have hxb : s x b = s x d + s d b := by
    rw [hDivLeft, hDivRight, hDivRight, hAlt', sub_zero, sub_eq_zero] at hXd
    exact (sub_eq_iff_eq_add.mp hXd).trans (add_comm _ _)
  change s x y = s (x * y / d) (b / x)
  rw [hDivRight, hDivLeft, hDivLeft, hMulLeft, hMulLeft, hAlt', hyb, add_zero, zero_add,
    hxb, hSkew' d x, hSkew' y x]
  abel

end ClassFieldTheory.HilbertPairing
