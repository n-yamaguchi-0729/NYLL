/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Algebra.Valued.ValuationTopology
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.Choose
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.LocalSubring
import StacksFrontier.RingTheory.Valuation.StrictlyHenselian

/-!
# Partial fractions with invertible reduction

After clearing denominators, specialization at the poles witnesses a nonzero
determinant polynomial over the residue field. A product of cofinite subsets
of this infinite field is Zariski dense. One specialization therefore handles
all rows and all forbidden values at once.
-/

@[expose] public section

namespace Valued

open IsLocalRing

section

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {r : ℕ}

private def numerator (t : ι → R) (m : Fin r → Fin r → ι → ℤ) (x : Fin r → R) :
    Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j ↦ ∑ a, (∏ b ∈ Finset.univ.erase a, (x i - t b)) * (m i j a : R)

private theorem map_numerator {B : Type*} [CommRing B] (f : R →+* B)
    (t : ι → R) (m : Fin r → Fin r → ι → ℤ) (x : Fin r → R) :
    f.mapMatrix (numerator t m x) = numerator (f ∘ t) m (f ∘ x) := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, numerator, Matrix.of_apply,
    map_sum, map_mul, map_prod, map_sub, map_intCast, Function.comp_apply]

private theorem map_coefficients {B : Type*} [CommRing B] (f : R →+* B)
    (a : Fin r → Fin r → ℤ) :
    f ((Matrix.of fun i j ↦ (a i j : R)).det) = (Matrix.of fun i j ↦ (a i j : B)).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact map_intCast f (a i j)

open MvPolynomial in
private theorem choose_residues {k : Type*} [Field k] [Infinite k]
    (t : ι → k) (ht : Function.Injective t) (m : Fin r → Fin r → ι → ℤ)
    (a : Fin r → ι) (hd : (Matrix.of fun i j ↦ (m i j (a i) : k)).det ≠ 0)
    (F : Fin r → Set k) (hF : ∀ i, (F i).Finite) :
    ∃ x : Fin r → k, (∀ i, x i ∉ F i) ∧ (numerator t m x).det ≠ 0 := by
  let p : MvPolynomial (Fin r) k := (numerator (C ∘ t) m X).det
  have hp (x : Fin r → k) : eval x p = (numerator t m x).det := by
    unfold p
    rw [RingHom.map_det, map_numerator]
    have hC : eval x ∘ C ∘ t = t := by
      funext i
      simp only [Function.comp_apply, eval_C]
    have hX : eval x ∘ X = x := by
      funext i
      simp only [Function.comp_apply, eval_X]
    rw [hC, hX]
  have hp0 : p ≠ 0 := by
    intro h
    have he := hp (t ∘ a)
    rw [h, map_zero] at he
    let c (i : Fin r) := ∏ b ∈ Finset.univ.erase (a i), (t (a i) - t b)
    have hrow : numerator t m (t ∘ a) =
        Matrix.of fun i j ↦ c i * (Matrix.of fun i j ↦ (m i j (a i) : k)) i j := by
      ext i j
      change (∑ u, (∏ b ∈ Finset.univ.erase u, (t (a i) - t b)) * (m i j u : k)) = _
      rw [Finset.sum_eq_single_of_mem (a i) (Finset.mem_univ _)]
      · rfl
      · intro u _ hu
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hu.symm, Finset.mem_univ _⟩)
          (sub_self (t (a i))), zero_mul]
    rw [hrow, Matrix.det_mul_column] at he
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_) hd he.symm
    exact Finset.prod_ne_zero_iff.mpr fun b hb ↦
      sub_ne_zero.mpr (ht.ne (Finset.mem_erase.mp hb).1.symm)
  by_contra h
  apply hp0
  apply MvPolynomial.funext_set (fun i ↦ (F i)ᶜ) (fun i ↦ (hF i).infinite_compl)
  intro x hx
  rw [hp, map_zero]
  exact Classical.byContradiction fun hne ↦ h ⟨x, fun i ↦ hx i (Set.mem_univ i), hne⟩

end

section

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)

private theorem reduction_zero (a : w.valuationSubring) :
    residue w.valuationSubring a = 0 ↔ w (a : K) < 1 := by
  rw [residue_eq_zero_iff, w.valuationSubring.valuation_lt_one_iff,
    w.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one]

private theorem reduction_unit (a : w.valuationSubring) :
    residue w.valuationSubring a ≠ 0 ↔ w (a : K) = 1 := by
  rw [ne_eq, reduction_zero, not_lt]
  exact ⟨fun h ↦ le_antisymm a.property h, fun h ↦ h.ge⟩

private theorem close_matrix {r : ℕ}
    (N : Matrix (Fin r) (Fin r) w.valuationSubring)
    (hN : residue w.valuationSubring N.det ≠ 0)
    (M : Matrix (Fin r) (Fin r) K) (h : ∀ i j, w (M i j - (N i j : K)) < 1) :
    w M.det = 1 := by
  let ρ := residue w.valuationSubring
  have hm (i j) : w (M i j) ≤ 1 := by
    have h' := w.map_add_le (h i j).le (show w (N i j : K) ≤ 1 from (N i j).property)
    rwa [sub_add_cancel] at h'
  let D : Matrix (Fin r) (Fin r) w.valuationSubring := Matrix.of fun i j ↦ ⟨M i j, hm i j⟩
  have he : ρ.mapMatrix D = ρ.mapMatrix N := by
    ext i j
    change ρ (D i j) = ρ (N i j)
    rw [← sub_eq_zero, ← map_sub]
    exact (reduction_zero w _).mpr (h i j)
  have he' : ρ D.det = ρ N.det := by rw [RingHom.map_det, RingHom.map_det, he]
  have hd := (reduction_unit w D.det).mp (he'.trans_ne hN)
  change w (w.valuationSubring.subtype D.det) = 1 at hd
  rw [RingHom.map_det] at hd
  exact hd

end

theorem exists_forall_v_sub_eq_one_and_v_det_eq_one_of_v_sub_sum_div_lt_one
    (K : Type*) [Field K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    [hv : Valued K Γ₀] [IsAlgClosed K]
    {ι : Type*} [Fintype ι] (t : ι → K)
    (ht : ∀ a : ι, Valued.v (t a) ≤ 1) (htsep : ∀ a a' : ι, a ≠ a' → 1 ≤ Valued.v (t a - t a'))
    {r : ℕ} (m : Fin r → Fin r → ι → ℤ) (a₀ : Fin r → ι)
    (hdet : Valued.v (Matrix.of (fun i j : Fin r => ((m i j (a₀ i) : ℤ) : K))).det = 1)
    (S : Fin r → Finset K) :
    ∃ b : Fin r → K,
      (∀ i, Valued.v (b i) ≤ 1) ∧
      (∀ i a, Valued.v (b i - t a) = 1) ∧
      (∀ i, ∀ s ∈ S i, 1 ≤ Valued.v (b i - s)) ∧
      ∀ d : Matrix (Fin r) (Fin r) K,
        (∀ i j, Valued.v (d i j - ∑ a, (m i j a : K) / (b i - t a)) < 1) →
        Valued.v d.det = 1 := by
  classical
  let w := hv.v
  let A := w.valuationSubring
  let ρ := residue A
  let u (a : ι) : A := ⟨t a, ht a⟩
  have : IsAlgClosed (IsLocalRing.ResidueField A) :=
    IsLocalRing.isAlgClosed_residueField_of_isIntegrallyClosed (↥A) K
  have hinj : Function.Injective (ρ ∘ u) := by
    intro a b h
    by_contra hab
    have hzero : ρ (u a - u b) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr h
    exact (htsep a b hab).not_gt ((reduction_zero w _).mp hzero)
  let M := Matrix.of fun i j ↦ (m i j (a₀ i) : A)
  have hunit : ρ M.det ≠ 0 := by
    apply (reduction_unit w _).mpr
    change w (A.subtype M.det) = 1
    exact (congrArg w (map_coefficients A.subtype
      (fun i j ↦ m i j (a₀ i)))).trans hdet
  have hd : (Matrix.of fun i j ↦ ((m i j (a₀ i) : ℤ) : IsLocalRing.ResidueField A)).det ≠ 0 :=
    (map_coefficients ρ (fun i j ↦ m i j (a₀ i))).symm.trans_ne hunit
  let F (i : Fin r) := Finset.univ.image t ∪ S i
  let forbidden (i : Fin r) := ρ '' (A.subtype ⁻¹' (F i : Set K))
  have hfinite (i) : (forbidden i).Finite :=
    ((F i).finite_toSet.preimage A.subtype_injective.injOn).image ρ
  obtain ⟨x, hx, hnx⟩ := choose_residues _ hinj m a₀ hd forbidden hfinite
  choose b hb using fun i ↦ residue_surjective (x i)
  have avoid (i) (s : K) (hs : s ∈ F i) : 1 ≤ w ((b i : K) - s) := by
    apply le_of_not_gt
    intro h
    have hs' : w s ≤ 1 := by
      have hsub := w.map_sub_le (show w (b i : K) ≤ 1 from (b i).property) h.le
      rwa [sub_sub_cancel] at hsub
    let c : A := ⟨s, hs'⟩
    have he : ρ (b i - c) = 0 := (reduction_zero w _).mpr h
    rw [map_sub, sub_eq_zero] at he
    exact hx i ⟨c, hs, he.symm.trans (hb i)⟩
  have hdiff (i a) : w ((b i : K) - t a) = 1 :=
    le_antisymm (w.map_sub_le (show w (b i : K) ≤ 1 from (b i).property) (ht a))
      (avoid i _ (Finset.mem_union_left _ (Finset.mem_image_of_mem t (Finset.mem_univ a))))
  refine ⟨fun i ↦ b i, fun i ↦ (b i).property, hdiff,
    fun i s hs ↦ avoid i s (Finset.mem_union_right _ hs), fun d h ↦ ?_⟩
  let D (i : Fin r) := ∏ a, ((b i : K) - t a)
  have hD (i) : w (D i) = 1 := by
    unfold D
    rw [map_prod]
    exact Finset.prod_eq_one fun a _ ↦ hdiff i a
  have hN : ρ (numerator u m b).det ≠ 0 := by
    rw [RingHom.map_det, map_numerator, show ρ ∘ b = x from funext hb]
    exact hnx
  have hscaled : w (Matrix.of fun i j ↦ D i * d i j).det = 1 := by
    refine close_matrix w (numerator u m b) hN _ ?_
    intro i j
    have hclear : ((numerator u m b i j : A) : K) =
        D i * ∑ a, (m i j a : K) / ((b i : K) - t a) := by
      change A.subtype.mapMatrix (numerator u m b) i j = _
      rw [map_numerator]
      simp only [numerator, Matrix.of_apply, Function.comp_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hn := w.ne_zero_iff.mp ((hdiff i a).trans_ne one_ne_zero)
      have hprod : (∏ l ∈ Finset.univ.erase a, ((b i : K) - t l)) *
          ((b i : K) - t a) = D i :=
        Finset.prod_erase_mul _ _ (Finset.mem_univ a)
      rw [← hprod, mul_assoc, mul_div_cancel₀ _ hn]
      rfl
    change w (D i * d i j - ((numerator u m b i j : A) : K)) < 1
    rw [hclear, ← mul_sub, map_mul, hD, one_mul]
    exact h i j
  rw [Matrix.det_mul_column, map_mul, map_prod,
    Finset.prod_eq_one (fun i _ ↦ hD i), one_mul] at hscaled
  exact hscaled

end Valued
