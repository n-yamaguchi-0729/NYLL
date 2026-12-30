/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Tactic.Choose
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Nyll.ValuedFieldTheory.Valuation.PrincipalUnitTorsion
import Nyll.ValuedFieldTheory.LocalField.Padic.ResidueInverseLimit

/-!
# Translation on a tower of radicals

On a single fibre, fixing the cyclic generator makes the action a translation.
The translations define an element of the inverse limit of finite residue rings.
-/

@[expose] public section

namespace ValuationSubring

open IsLocalRing LocalFieldTheory.PadicResidues

private theorem fibre_translation {L : Type*} [Field L] {n : ℕ} [NeZero n] {z x : L}
    (hz : IsPrimitiveRoot z n) (hx : x ^ n ≠ 0)
    (σ : L ≃+* L) (hs : σ z = z) (hfix : σ (x ^ n) = x ^ n) :
    ∃ i : ℕ, i < n ∧ ∀ y : L, y ^ n = x ^ n → σ y = z ^ i * y := by
  have hratio (a : L) (ha : a ^ n = x ^ n) : ∃ j : ℕ, j < n ∧ z ^ j = a / x :=
    hz.eq_pow_of_pow_eq_one (by rw [div_pow, ha, div_self hx])
  obtain ⟨i, hi, hix⟩ := hratio (σ x) ((map_pow σ x n).symm.trans hfix)
  refine ⟨i, hi, fun y hy ↦ ?_⟩
  obtain ⟨j, _, hj⟩ := hratio y hy
  have hx0 : x ≠ 0 := by
    intro h
    have hn : n ≠ 0 := (lt_of_le_of_lt (Nat.zero_le i) hi).ne'
    exact hx (by rw [h, zero_pow hn])
  rw [← (eq_div_iff hx0).mp hj, map_mul, map_pow, hs, ← (eq_div_iff hx0).mp hix,
    mul_left_comm]

theorem exists_padicInt_forall_apply_eq_pow_appr_mul_of_pow_eq_of_residue_eq
    {L : Type*} [Field L] [IsAlgClosed L] (A : ValuationSubring L)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : IsUnit ((ℓ : ℕ) : IsLocalRing.ResidueField A))
    (ζ : ℕ → L) (hζ : ∀ k, IsPrimitiveRoot (ζ k) (ℓ ^ k)) (hζc : ∀ k, ζ (k + 1) ^ ℓ = ζ k)
    (π : L) (hπ0 : π ≠ 0)
    (σ : L ≃+* L) (hσπ : σ π = π)
    (hσres : ∀ (a : A) (h : σ (a : L) ∈ A), IsLocalRing.residue A ⟨σ (a : L), h⟩ =
      IsLocalRing.residue A a) :
    ∃ t : ℤ_[ℓ], (∀ (k : ℕ) (r : L), r ^ (ℓ ^ k) = π → σ r = ζ k ^ (t.appr k) * r) ∧
      (IsUnit t ↔ ∃ r : L, r ^ ℓ = π ∧ σ r ≠ r) := by
  have hp : ℓ.Prime := Fact.out
  have hn (k : ℕ) := pow_ne_zero k hp.ne_zero
  have fixed (k : ℕ) : σ (ζ k) = ζ k := by
    let a : A := ⟨ζ k, A.mem_of_nat_pow_eq_one (hn k) (hζ k).pow_eq_one⟩
    have hs : σ (a : L) ^ (ℓ ^ k) = 1 := by
      rw [← map_pow, show (a : L) ^ (ℓ ^ k) = 1 from (hζ k).pow_eq_one, map_one]
    have hm := A.mem_of_nat_pow_eq_one (hn k) hs
    have hc : ((ℓ ^ k : ℕ) : ResidueField A) ≠ 0 := by
      rw [Nat.cast_pow]
      exact pow_ne_zero k hℓ.ne_zero
    exact congrArg A.subtype
      (eq_of_pow_eq_one_of_residue_eq_of_natCast_ne_zero hc (a := ⟨σ (a : L), hm⟩) (b := a)
        (Subtype.ext hs) (Subtype.ext (hζ k).pow_eq_one) (hσres a hm))
  have roots (k : ℕ) := IsAlgClosed.exists_pow_nat_eq π (Nat.pos_of_ne_zero (hn k))
  have level (k : ℕ) :
      ∃ i : ℕ, i < ℓ ^ k ∧ ∀ r : L, r ^ (ℓ ^ k) = π → σ r = ζ k ^ i * r := by
    obtain ⟨x, hx⟩ := roots k
    rw [← hx] at hπ0 hσπ ⊢
    exact fibre_translation (hζ k) hπ0 σ (fixed k) hσπ
  choose e small act using level
  let a (n : ℕ) : ZMod (ℓ ^ n) := e n
  have compat : a ∈ compatibleResidues ℓ := by
    apply compatibleResidues_of_adjacent
    intro n
    obtain ⟨y, hy⟩ := roots (n + 1)
    have hdown : (y ^ ℓ) ^ (ℓ ^ n) = π := by rw [← pow_mul, ← pow_succ', hy]
    have hy0 : y ^ ℓ ≠ 0 := fun h ↦ hπ0 (by rw [← hdown, h, zero_pow (hn n)])
    have h := act n _ hdown
    rw [map_pow, act (n + 1) _ hy, mul_pow, ← pow_mul, mul_comm (e _) ℓ,
      pow_mul, hζc] at h
    unfold a
    rw [map_natCast, ZMod.natCast_eq_natCast_iff, (hζ n).eq_orderOf]
    exact ((hζ n).isOfFinOrder (hn n)).pow_eq_pow_iff_modEq.mp (mul_right_cancel₀ hy0 h)
  let t := residueLimit ℓ ⟨a, compat⟩
  have red (k : ℕ) : PadicInt.toZModPow k t = (e k : ZMod (ℓ ^ k)) :=
    residueLimit_spec ℓ ⟨a, compat⟩ k
  have digit (k : ℕ) : t.appr k = e k := by
    have h : (t.appr k : ZMod (ℓ ^ k)) = (e k : ZMod (ℓ ^ k)) := red k
    exact (ZMod.val_natCast_of_lt (PadicInt.appr_lt t k)).symm.trans
      ((congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt (small k)))
  refine ⟨t, fun k r hr ↦ by rw [digit]; exact act k r hr, ?_⟩
  have criterion : ¬ IsUnit t ↔ ζ 1 ^ e 1 = 1 := by
    have hker : ¬ IsUnit t ↔ PadicInt.toZModPow 1 t = 0 := by
      rw [← _root_.mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
        PadicInt.maximalIdeal_eq_span_p,
        ← RingHom.mem_ker, PadicInt.ker_toZModPow, pow_one]
    rw [hker, red, ZMod.natCast_eq_zero_iff, (hζ 1).pow_eq_one_iff_dvd]
  rw [← not_iff_not, criterion, not_exists]
  constructor
  · intro h r hmov
    exact hmov.2 (by rw [act 1 r (by rw [pow_one, hmov.1]), h, one_mul])
  · intro h
    obtain ⟨r, hr⟩ := roots 1
    have hr' : r ^ ℓ = π := by simpa only [pow_one] using hr
    have hr0 : r ≠ 0 := fun h ↦ hπ0 (by rw [← hr', h, zero_pow hp.ne_zero])
    have heq : σ r = r := Classical.byContradiction fun he ↦ h r ⟨hr', he⟩
    exact mul_right_cancel₀ hr0 ((act 1 r hr).symm.trans (heq.trans (one_mul r).symm))

end ValuationSubring
