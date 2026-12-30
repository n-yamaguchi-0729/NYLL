/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Regular.Polar
public import Nyll.AlgebraicCurves.Places.Taylor.PDigitsUnique
public import Nyll.AlgebraicCurves.Places.Taylor.DerivationCoefficients
public import Nyll.AlgebraicCurves.Differentials.Cartier.CartierCoordinates

/-! # Cartier and the pole filtration

The summands in a parameter expansion have different orders modulo the
characteristic. Adding them one at a time preserves any dominant pole.
Clearing a pole by a power divisible by the characteristic then gives the
bound for the Cartier image.
-/

@[expose] public section

namespace AlgebraicCurve.Place

open KaehlerDifferential

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

private theorem separate_poles (v : Place K F) {ι : Type*} (u : ι → F)
    (distinct : ∀ i j, 1 < v.adicValuation (u i) →
      v.adicValuation (u i) = v.adicValuation (u j) → i = j)
    (s : Finset ι) :
    (∀ i ∈ s, v.adicValuation (u i) ≤ 1) ∨
      ∃ i ∈ s, 1 < v.adicValuation (u i) ∧
        v.adicValuation (∑ j ∈ s, u j) = v.adicValuation (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact .inl fun i hi => (Finset.notMem_empty i hi).elim
  | @insert i s fresh ih =>
    rw [Finset.sum_insert fresh]
    rcases ih with bounded | ⟨j, hj, pole, eq⟩
    · rcases le_or_gt (v.adicValuation (u i)) 1 with small | large
      · left
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | member
        · exact small
        · exact bounded k member
      · exact .inr ⟨i, Finset.mem_insert_self _ _, large,
          v.adicValuation.map_add_eq_of_lt_left
            ((v.adicValuation.map_sum_le bounded).trans_lt large)⟩
    · right
      rw [show v.adicValuation (u i + ∑ k ∈ s, u k) =
          max (v.adicValuation (u i)) (v.adicValuation (∑ k ∈ s, u k)) from
        v.adicValuation.map_add_of_distinct_val
          (fun same => fresh ((distinct j i pole (eq.symm.trans same.symm)) ▸ hj)), eq]
      rcases le_total (v.adicValuation (u i)) (v.adicValuation (u j)) with le | ge
      · exact ⟨j, Finset.mem_insert_of_mem hj, pole, max_eq_right le⟩
      · exact ⟨i, Finset.mem_insert_self _ _, pole.trans_le ge, max_eq_left ge⟩

private theorem integral_digit (v : Place K F) {p : ℕ} (hp : 0 < p)
    {t : F} (ht : v.ord t = 1) (a : Fin p → F)
    (mem : (∑ i, a i ^ p * t ^ (i : ℕ)) ∈ v.toValuationSubring) (i : Fin p) :
    0 ≤ v.ord (a i) := by
  let u (j : Fin p) := a j ^ p * t ^ (j : ℕ)
  have tn : t ≠ 0 := fun h => zero_ne_one (v.ord_zero.symm.trans ((congrArg v.ord h).symm.trans ht))
  have formula (j : Fin p) (nz : a j ≠ 0) :
      v.ord (u j) = (p : ℤ) * v.ord (a j) + j.val := by
    unfold u
    rw [v.ord_mul (pow_ne_zero _ nz) (pow_ne_zero _ tn), ← zpow_natCast,
      ← zpow_natCast, v.ord_zpow, v.ord_zpow, ht, mul_one]
  have label (j : Fin p) (pole : 1 < v.adicValuation (u j)) :
      v.ord (u j) % (p : ℤ) = j.val := by
    have nz : a j ≠ 0 := by
      intro h
      apply pole.not_ge
      simp only [u, h, zero_pow hp.ne', zero_mul, map_zero, zero_le_one]
    rw [formula j nz, Int.mul_add_emod_self_left,
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast j.isLt)]
  have distinct (j k : Fin p) (pole : 1 < v.adicValuation (u j))
      (eq : v.adicValuation (u j) = v.adicValuation (u k)) : j = k := by
    have same : v.ord (u j) = v.ord (u k) := by simp only [Place.ord, eq]
    have ids := label j pole
    rw [same, label k (pole.trans_eq eq)] at ids
    exact Fin.ext (by exact_mod_cast ids.symm)
  have bounded := (separate_poles v u distinct Finset.univ).resolve_right (by
    rintro ⟨j, _, pole, eq⟩
    exact pole.not_ge (eq.ge.trans (v.mem_iff_adicValuation_le_one.mp mem)))
  have order := v.ord_nonneg_of_mem (v.mem_iff_adicValuation_le_one.mpr (bounded i
    (Finset.mem_univ i)))
  rcases eq_or_ne (a i) 0 with zero | nz
  · rewrite [zero, v.ord_zero]
    exact le_rfl
  rw [formula i nz] at order
  by_contra! neg
  have bound : (i.val : ℤ) < p := by exact_mod_cast i.isLt
  have h := mul_le_mul_of_nonneg_left (show v.ord (a i) ≤ -1 by omega) (Int.natCast_nonneg p)
  rw [mul_neg_one] at h
  omega

theorem exists_cartier_smul_of_ord_nonneg
    [IsCurveOver K F] (p : ℕ) [hp : Fact p.Prime] [CharP K p] [CharP F p] [PerfectField K]
    (x : F) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (C : Ω[F⁄K] →+ Ω[F⁄K]) (hsemi : ∀ (f : F) (ω : Ω[F⁄K]), C (f ^ p • ω) = f • C ω)
    (hker : ∀ f : F, C (D K F f) = 0) (hlog : ∀ f : F, C (f ^ (p - 1) • D K F f) = D K F f)
    (v : Place K F) {t : F} (ht : v.ord t = 1) (hDt : D K F t ≠ 0) {g : F}
    (hg : 0 ≤ v.ord g) :
    ∃ g' : F, 0 ≤ v.ord g' ∧ C (g • D K F t) = g' • D K F t := by
  obtain ⟨a, expansion, _⟩ := pDigits_existsUnique p x hDt g
  have mem := v.integral_iff_order.mpr hg
  rw [expansion] at mem ⊢
  refine ⟨_, ?_, cartier_apply_pDigits p C hsemi hker hlog t a⟩
  exact integral_digit v hp.out.pos ht a mem _

end AlgebraicCurve.Place

open KaehlerDifferential

theorem AlgebraicCurve.Place.exists_eq_smul_dCoord_and_uniformizer_pow_mul_mem_of_cartierLaws
    {K : Type*} {F : Type*} [Field K] [Field F] [Algebra K F] [AlgebraicCurve.IsCurveOver K F]
    (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectField K]
    (x : F) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (C : Ω[F⁄K] →+ Ω[F⁄K])
    (hC1 : ∀ (f : F) (ω : Ω[F⁄K]), C (f ^ p • ω) = f • C ω)
    (hC2 : ∀ f : F, C (KaehlerDifferential.D K F f) = 0)
    (hC3 : ∀ f : F, C (f ^ (p - 1) • KaehlerDifferential.D K F f) = KaehlerDifferential.D K F f)
    (v : AlgebraicCurve.Place K F) (ω : Ω[F⁄K]) :
    ∀ (n : ℕ) (f : F), ω = f • v.dCoord → v.uniformizer ^ n * f ∈ v.toValuationSubring →
      ∃ g : F, C ω = g • v.dCoord ∧
        v.uniformizer ^ ((n + p - 1) / p) * g ∈ v.toValuationSubring := by
  intro n f eq pole
  have hp : p.Prime := Fact.out
  have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  let k := (n + p - 1) / p
  have enough : n ≤ k * p := by
    have rem := Nat.mod_lt (n + p - 1) hp.pos
    have total := Nat.mod_add_div (n + p - 1) p
    unfold k
    rw [Nat.mul_comm ((n + p - 1) / p)]
    omega
  let b := v.uniformizer ^ k
  have regular : b ^ p * f ∈ v.toValuationSubring := by
    unfold b
    rw [← pow_mul, ← Nat.sub_add_cancel enough, pow_add, mul_assoc]
    exact mul_mem (pow_mem v.uniformizer_mem_toValuationSubring _) pole
  have basis := AlgebraicCurve.Place.D_ne_zero_of_ord_eq_one x v v.ord_uniformizer
  obtain ⟨a, integral, image⟩ := v.exists_cartier_smul_of_ord_nonneg
    p x C hC1 hC2 hC3 v.ord_uniformizer basis (v.ord_nonneg_of_mem regular)
  have scaled : b • C ω = a • v.dCoord := by
    rw [← hC1, eq, smul_smul, v.dCoord_eq]
    exact image
  have nz : b ≠ 0 := pow_ne_zero k v.uniformizer_ne_zero
  refine ⟨b⁻¹ * a, ?_, ?_⟩
  · apply smul_right_injective _ nz
    dsimp only
    rw [scaled, smul_smul, mul_inv_cancel_left₀ nz]
  · change b * (b⁻¹ * a) ∈ v.toValuationSubring
    rw [mul_inv_cancel_left₀ nz]
    exact v.integral_iff_order.mpr integral
