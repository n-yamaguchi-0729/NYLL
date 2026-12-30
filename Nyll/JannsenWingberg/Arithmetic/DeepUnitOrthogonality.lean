/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.DeepUnitSymbol
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.PrincipalUnitValuation
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Kummer.MathlibHilbertPairing
import Nyll.JannsenWingberg.Arithmetic.DeepPrincipalPowers
import Nyll.JannsenWingberg.Arithmetic.CyclotomicRamification
import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.NormalizedIntegerValuation
import Mathlib.Tactic.Ring

/-! # Orthogonality of principal-unit filtrations -/

public section

namespace ClassFieldTheory.HilbertPairing

open LocalFieldTheory
open scoped ValuativeRel

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ+}

/-- Unit classes at depths whose sum consists of powers annihilate one another
under an alternating Steinberg pairing at odd exponent. -/
theorem symbol_eq_one_of_principalUnit_depths (B : HilbertPairing K n) (hn : Odd (n : ℕ))
    (hSt : B.IsSteinberg) (hSkew : B.IsSkewSymmetric)
    (hAlt : ∀ u : PowerClassGroup K n, B u u = 1) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hPower : fieldPrincipalUnits K (i + j) ≤ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range)
    {x y : Kˣ} (hx : x ∈ fieldPrincipalUnits K i) (hy : y ∈ fieldPrincipalUnits K j) :
    B.symbol x y = 1 := by
  by_cases hby : (y : K) - 1 = 0
  · have hy₁ : y = 1 := Units.ext (sub_eq_zero.mp hby)
    rw [hy₁, symbol, map_one, map_one]
  let v := localIntegerValuation K
  let : v.IsRankOneDiscrete := (localIntegerValuation_isCompleteDiscrete K).isRankOneDiscrete
  let : v.Compatible := (Valuation.compatible_iff_isEquiv v).mpr <|
    (Valuation.isEquiv_iff_valuationSubring v (ValuativeRel.valuation K)).mpr <| by
      change (localIntegerValuation K).valuationSubring =
        (ValuativeRel.valuation K).valuationSubring
      rw [localIntegerValuation_valuationSubring_eq, localCompleteDVF_valuation_eq]
      rfl
  have hV := localIntegerValuation_surjective K
  have hDepthX := (mem_fieldPrincipalUnits_iff_valuation_sub_one_le K v hV x hi).mp hx
  have hDepthY := (mem_fieldPrincipalUnits_iff_valuation_sub_one_le K v hV y hj).mp hy
  have hxSmall : v ((x : K) - 1) < 1 := hDepthX.trans_lt (by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega)
  have hySmall : v ((y : K) - 1) < 1 := hDepthY.trans_lt (by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega)
  let a : K := (x : K) - 1
  let b := Units.mk0 ((y : K) - 1) hby
  let d : K := 1 + (a + (b : K))
  have hsmall : v (d - 1) < v 1 := by
    rw [show d - 1 = a + (b : K) by dsimp only [d]; ring, map_one]
    exact v.map_add_lt hxSmall hySmall
  have hdValue : v d = 1 := (v.map_eq_of_sub_lt hsmall).trans (map_one v)
  have hdNonzero : d ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hdValue
    exact zero_ne_one hdValue
  let z := Units.mk0 d hdNonzero
  have hyEq : (y : K) = 1 + (b : K) := by
    change (y : K) = 1 + ((y : K) - 1)
    ring
  have hdEq : (z : K) = (x : K) + (b : K) := by
    change d = (x : K) + (b : K)
    dsimp only [d, a]
    ring
  let u := x * y / z
  have huEq : ((u : Kˣ) : K) - 1 = a * (b : K) / d := by
    simp only [u, z, Units.val_div_eq_div_val, Units.val_mul, Units.val_mk0]
    rw [div_sub_one hdNonzero]
    congr 1
    rw [hyEq, show d = (x : K) + (b : K) from hdEq]
    dsimp only [a]
    ring
  have huDepth : u ∈ fieldPrincipalUnits K (i + j) := by
    apply (mem_fieldPrincipalUnits_iff_valuation_sub_one_le K v hV u (by omega)).mpr
    rw [huEq, map_div₀, hdValue, div_one, map_mul, Nat.cast_add, neg_add, WithZero.exp_add]
    exact mul_le_mul' hDepthX hDepthY
  have hu : powerClass K n u = 1 := by
    change QuotientGroup.mk' ((powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range) u = 1
    exact (QuotientGroup.eq_one_iff (N := (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range) u).mpr
      (hPower huDepth)
  rw [symbol_of_principal_units B hn hSt hSkew hAlt x y b z hyEq hdEq]
  change B (powerClass K n u) (powerClass K n (b / x)) = 1
  rw [hu, map_one, MonoidHom.one_apply]

end ClassFieldTheory.HilbertPairing

namespace ClassFieldTheory

open LocalFieldTheory DiscreteValuationField.LocalField
open scoped ValuativeRel

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [CharZero K]

/-- Above the sum-of-depths cutoff, the actual local Hilbert symbol vanishes on the
specified principal-unit classes. -/
theorem localHilbertSymbol_eq_one_of_principalUnit_cutoff (n : ℕ+)
    (hn : Odd (n : ℕ)) (hμ : (primitiveRoots (n : ℕ) K).Nonempty) (k : ℕ)
    (hpn : (n : ℕ) = (ofWithZeroValuation (localIntegerValuation K)).residueCharacteristic)
    (he : ramificationIndexOfWithZeroValuation (localIntegerValuation K) = ((n : ℕ) - 1) * k)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hDepth : (n : ℕ) * k + 1 ≤ i + j)
    {x y : Kˣ} (hx : x ∈ fieldPrincipalUnits K i) (hy : y ∈ fieldPrincipalUnits K j) :
    localHilbertSymbol K n (Nat.cast_ne_zero.mpr n.ne_zero) hμ x y = 1 := by
  let hChar : ((n : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  let B := localHilbertPairing K n hChar hμ
  have hB := localHilbertPairing_isLocalHilbertPairing K n hChar hμ
  have hAlt (a : PowerClassGroup K n) : B a a = 1 := by
    let w := B a a
    have hskew : w = w⁻¹ := hB.2.1 a a
    have hw2 : w ^ 2 = 1 := by
      rw [pow_two, show w * w = w * w⁻¹ from congrArg (w * ·) hskew, mul_inv_cancel]
    have hwp : w ^ (n : ℕ) = 1 := Subtype.ext ((mem_rootsOfUnity _ _).mp w.property)
    obtain ⟨r, hr⟩ := hn
    have hrepr := congrArg (fun j : ℕ => w ^ j) hr
    rw [pow_add, pow_mul, hw2, one_pow, pow_one, one_mul] at hrepr
    exact hrepr.symm.trans hwp
  have hpowers : fieldPrincipalUnits K (i + j) ≤ (powMonoidHom (n : ℕ) : Kˣ →* Kˣ).range := by
    have h := fieldPrincipalUnits_cutoff_le_residueCharacteristic_powers K k
      (by rw [← hpn]; exact he)
    rw [← hpn] at h
    exact (Subgroup.map_mono (principalUnits_antitone K hDepth)).trans h
  rw [← localHilbertPairing_powerClass]
  exact HilbertPairing.symbol_eq_one_of_principalUnit_depths B hn hB.1 hB.2.1 hAlt hi hj
    hpowers hx hy

/-- At the residue-prime exponent of a local field containing the primitive root,
the depth cutoff is computed from its original normalized ramification index. -/
theorem localHilbertSymbol_eq_one_of_principalUnit_sum_depths (n : ℕ+)
    (hn : Odd (n : ℕ)) (hμ : (primitiveRoots (n : ℕ) K).Nonempty)
    (hpn : (n : ℕ) = (ofWithZeroValuation (localIntegerValuation K)).residueCharacteristic)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hDepth : (n : ℕ) * (ramificationIndexOfWithZeroValuation (localIntegerValuation K) /
      ((n : ℕ) - 1)) + 1 ≤ i + j)
    {x y : Kˣ} (hx : x ∈ fieldPrincipalUnits K i) (hy : y ∈ fieldPrincipalUnits K j) :
    localHilbertSymbol K n (Nat.cast_ne_zero.mpr n.ne_zero) hμ x y = 1 := by
  obtain ⟨ζ, hζ⟩ := hμ
  have hroot := (mem_primitiveRoots n.pos).mp hζ
  rw [hpn] at hroot
  have hdiv := residueCharacteristic_sub_one_dvd_ramificationIndex_of_root K hroot
  rw [← hpn] at hdiv
  have he := (Nat.div_mul_cancel hdiv).symm.trans (Nat.mul_comm _ _)
  exact localHilbertSymbol_eq_one_of_principalUnit_cutoff n hn ⟨ζ, hζ⟩ _ hpn he hi hj hDepth hx hy

end ClassFieldTheory
