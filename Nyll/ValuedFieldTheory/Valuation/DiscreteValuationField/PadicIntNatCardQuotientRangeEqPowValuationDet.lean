/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Quotient.Card
import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import StacksFrontier.RingTheory.OrderOfVanishing.Norm

/-! # The size of a p-adic cokernel from the order of its determinant -/

@[expose] public section

private theorem natCard_eq_residue_pow_of_length {R : Type*} [CommRing R] [IsLocalRing R]
    (n : ℕ) {M : Type*} [AddCommGroup M] [Module R M] (hlen : Module.length R M = n) :
    Nat.card M = Nat.card (IsLocalRing.ResidueField R) ^ n := by
  induction n generalizing M with
  | zero =>
    let : Subsingleton M := Module.length_eq_zero_iff.mp (by simpa only [Nat.cast_zero] using hlen)
    rw [Nat.card_of_subsingleton (0 : M), pow_zero]
  | succ n ih =>
    let : Nontrivial M := Module.length_pos_iff.mp (by rw [hlen]; exact_mod_cast n.succ_pos)
    have hfinite : Module.length R M ≠ ⊤ := hlen.symm ▸ ENat.natCast_ne_top _
    let : IsNoetherian R M :=
      (isFiniteLength_iff_isNoetherian_isArtinian.mp
        (Module.length_ne_top_iff.mp hfinite)).1
    obtain ⟨P, hP, _⟩ := (eq_top_or_exists_le_coatom (⊥ : Submodule R M)).resolve_left bot_ne_top
    let : IsSimpleModule R (M ⧸ P) := isSimpleModule_iff_isCoatom.mpr hP
    have hq : Nat.card (M ⧸ P) = Nat.card (IsLocalRing.ResidueField R) := by
      obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp ‹IsSimpleModule R (M ⧸ P)›
      have hI' := IsLocalRing.eq_maximalIdeal hI
      subst I
      exact Nat.card_congr e.toEquiv
    have hPF : Module.length R P ≠ ⊤ :=
      ne_top_of_le_ne_top hfinite (Module.length_le_of_injective P.subtype P.subtype_injective)
    have hsum := Module.length_eq_add_of_exact P.subtype P.mkQ P.subtype_injective
      P.mkQ_surjective (LinearMap.exact_subtype_mkQ P)
    rw [hlen, Module.length_eq_one R (M ⧸ P)] at hsum
    have hn := congrArg ENat.toNat hsum
    rw [ENat.toNat_natCast, ENat.toNat_add hPF ENat.one_ne_top, ENat.toNat_one] at hn
    have hPn : (Module.length R P).toNat = n := by omega
    have hPlen : Module.length R P = n :=
      (ENat.natCast_toNat hPF).symm.trans (congrArg (fun i : ℕ ↦ (i : ℕ∞)) hPn)
    rw [Submodule.card_eq_card_quotient_mul_card P, hq, ih hPlen, pow_succ]

private theorem natCard_padic_quotient_span {p : ℕ} [Fact p.Prime] {a : ℤ_[p]} (ha : a ≠ 0) :
    Nat.card (ℤ_[p] ⧸ Ideal.span {a}) = p ^ a.valuation := by
  have hspan : Ideal.span {a} = IsLocalRing.maximalIdeal ℤ_[p] ^ a.valuation := by
    rw [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_pow]
    calc
      _ = Ideal.span {(PadicInt.unitCoeff ha : ℤ_[p]) * (p : ℤ_[p]) ^ a.valuation} :=
        congrArg (fun b ↦ Ideal.span {b}) (PadicInt.unitCoeff_spec ha)
      _ = _ := Ideal.span_singleton_mul_left_unit (PadicInt.unitCoeff ha).isUnit _
  have hlen : Module.length ℤ_[p] (ℤ_[p] ⧸ Ideal.span {a}) = a.valuation := by
    rw [hspan, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  rw [natCard_eq_residue_pow_of_length _ hlen,
    Nat.card_congr (PadicInt.residueField (p := p)).toEquiv, Nat.card_zmod]

theorem PadicInt.natCard_quotient_range_eq_pow_valuation_det (p : ℕ) [Fact p.Prime]
    {T : Type*} [AddCommGroup T] [Module ℤ_[p] T] [Module.Free ℤ_[p] T] [Module.Finite ℤ_[p] T]
    (f : Module.End ℤ_[p] T) (hf : LinearMap.det f ≠ 0) :
    Nat.card (T ⧸ LinearMap.range f) = p ^ (LinearMap.det f).valuation := by
  let R := ℤ_[p]
  let K := FractionRing R
  let a : R := LinearMap.det f
  let : NoZeroSMulDivisors R T := by
    change NoZeroSMulDivisors ℤ_[p] T
    exact ⟨fun h ↦ smul_eq_zero.mp h⟩
  have hf_inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hker
    exact hf (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hker)
  have ha' : algebraMap R K a ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr hf
  have hdet : LinearMap.det (f.baseChange K) ≠ 0 := by
    rw [LinearMap.det_baseChange]
    exact ha'
  have hcoker := cokerLen_ne_top_of_baseChangeDet_ne_zero R K T f hdet
  have hspan : Module.length R (R ⧸ Ideal.span {a}) ≠ ⊤ :=
    Module.length_ne_top_iff.mpr (isFiniteLength_quotient_span_singleton R
      (mem_nonZeroDivisors_of_ne_zero hf))
  have hord (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) (h : x = y) :
      ordInt R x hx = ordInt R y hy := by subst y; rfl
  have hlen : (Module.length R (T ⧸ LinearMap.range f)).toNat =
      (Module.length R (R ⧸ Ideal.span {a})).toNat := by
    have h : ((Module.length R (T ⧸ LinearMap.range f)).toNat : ℤ) =
        ((Module.length R (R ⧸ Ideal.span {a})).toNat : ℤ) := calc
      _ = ordInt R (LinearMap.det (f.baseChange K)) hdet :=
        (ordInt_baseChangeDet_eq_length_cokernel R K T f hf_inj hdet).symm
      _ = ordInt R (algebraMap R K a) ha' := hord _ _ hdet ha' (LinearMap.det_baseChange f)
      _ = _ := ordInt_algebraMap R a hf ha'
    exact_mod_cast h
  calc
    Nat.card (T ⧸ LinearMap.range f) =
        Nat.card (IsLocalRing.ResidueField R) ^ (Module.length R (T ⧸ LinearMap.range f)).toNat :=
      natCard_eq_residue_pow_of_length _ (ENat.natCast_toNat hcoker).symm
    _ = Nat.card (R ⧸ Ideal.span {a}) := by
      rw [hlen]
      exact (natCard_eq_residue_pow_of_length _ (ENat.natCast_toNat hspan).symm).symm
    _ = p ^ a.valuation := natCard_padic_quotient_span hf
