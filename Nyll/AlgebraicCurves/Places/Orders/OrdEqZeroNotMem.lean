/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Basic

/-!
# Order zero from integrality of an element and its inverse
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Place_ord_eq_zero_of_not_mem_of_eval_monic_eq_zero_of_coeff_eq_aeval_inv_div

noncomputable section

open Polynomial

namespace ModularCurve
namespace Ws49
namespace N3

open AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem inv_mem_and_valuation_lt_one_of_not_mem (v : Place K F) {j : F}
    (hj : j ∉ v.toValuationSubring) :
    j⁻¹ ∈ v.toValuationSubring ∧ v.toValuationSubring.valuation j⁻¹ < 1 := by
  have h : j⁻¹ ∈ v.toValuationSubring.nonunits :=
    v.toValuationSubring.inv_mem_nonunits_iff.mpr (Or.inr hj)
  exact ⟨v.toValuationSubring.nonunits_subset h, v.toValuationSubring.mem_nonunits_iff.mp h⟩

private theorem coe_aeval (v : Place K F) {u : F} (hu : u ∈ v.toValuationSubring)
    (p : K[X]) :
    ((aeval (⟨u, hu⟩ : v.toValuationSubring) p : v.toValuationSubring) : F) = aeval u p := by
  change (algebraMap v.toValuationSubring F)
    (eval₂ (algebraMap K v.toValuationSubring) ⟨u, hu⟩ p) = eval₂ (algebraMap K F) u p
  rw [hom_eval₂, ← IsScalarTower.algebraMap_eq K v.toValuationSubring F]
  rfl

theorem aeval_mem (v : Place K F) {u : F} (hu : u ∈ v.toValuationSubring) (r : K[X]) :
    aeval u r ∈ v.toValuationSubring :=
  coe_aeval v hu r ▸ (aeval (⟨u, hu⟩ : v.toValuationSubring) r).property

theorem valuation_aeval_eq_one (v : Place K F) {u : F} (hu : u ∈ v.toValuationSubring)
    (hu1 : v.toValuationSubring.valuation u < 1) (q : K[X]) (hq : q.coeff 0 ≠ 0) :
    v.toValuationSubring.valuation (aeval u q) = 1 := by
  let O := v.toValuationSubring
  let a : O := ⟨u, hu⟩
  let e : O := aeval a q
  have ha : IsLocalRing.residue O a = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff]
    exact (O.valuation_lt_one_iff a).mpr hu1
  have he : IsLocalRing.residue O e = algebraMap K (IsLocalRing.ResidueField O) (q.coeff 0) := by
    change IsLocalRing.residue O (eval₂ (algebraMap K O) a q) = _
    rw [hom_eval₂, ha, eval₂_at_zero]
    exact congrArg (fun f : K →+* IsLocalRing.ResidueField O => f (q.coeff 0))
      (IsScalarTower.algebraMap_eq K O (IsLocalRing.ResidueField O)).symm
  have heunit : IsUnit e := (IsLocalRing.residue_ne_zero_iff_isUnit e).mp
    (he ▸ (map_ne_zero (algebraMap K (IsLocalRing.ResidueField O))).mpr hq)
  rw [← coe_aeval v hu q]
  exact (O.valuation_eq_one_iff e).mp heunit

theorem aeval_div_aeval_mem (v : Place K F) {u : F} (hu : u ∈ v.toValuationSubring)
    (hu1 : v.toValuationSubring.valuation u < 1) (p q : K[X]) (hq : q.coeff 0 ≠ 0) :
    aeval u p / aeval u q ∈ v.toValuationSubring := by
  let O := v.toValuationSubring
  let a : O := ⟨u, hu⟩
  let d : O := aeval a q
  have dh : O.valuation d = 1 := (coe_aeval v hu q).symm ▸ valuation_aeval_eq_one v hu hu1 q hq
  obtain ⟨w, hw⟩ := (O.valuation_eq_one_iff d).mpr dh
  have hmul : (↑(↑w⁻¹ : O) : F) * aeval u q = 1 := by
    rw [← coe_aeval v hu q]
    change (↑(↑w⁻¹ : O) : F) * (d : F) = 1
    rw [← hw, ← MulMemClass.coe_mul, Units.inv_mul, OneMemClass.coe_one]
  have he : ((aeval a p * (↑w⁻¹ : O) : O) : F) = aeval u p / aeval u q := by
    rw [MulMemClass.coe_mul, div_eq_mul_inv, eq_inv_of_mul_eq_one_left hmul]
    exact congrArg (fun t : F => t * (aeval u q)⁻¹) (coe_aeval v hu p)
  exact he ▸ (aeval a p * (↑w⁻¹ : O) : O).property

theorem mem_of_monic_of_coeff_eq_aeval_div (v : Place K F) {u : F} (hu : u ∈ v.toValuationSubring)
    (hu1 : v.toValuationSubring.valuation u < 1) {P : F[X]} (hP : P.Monic)
    (hcoeff : ∀ i, ∃ p q : K[X], q.coeff 0 ≠ 0 ∧ P.coeff i = aeval u p / aeval u q)
    {x : F} (hx : P.eval x = 0) : x ∈ v.toValuationSubring := by
  apply v.mem_of_eval_monic_eq_zero hP _ hx
  intro i
  obtain ⟨p, q, hq, hi⟩ := hcoeff i
  exact hi ▸ aeval_div_aeval_mem v hu hu1 p q hq

theorem ord_eq_zero_of_not_mem (v : Place K F) {j : F} (hj : j ∉ v.toValuationSubring)
    {P Q : F[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hPc : ∀ i, ∃ p q : K[X], q.coeff 0 ≠ 0 ∧ P.coeff i = aeval j⁻¹ p / aeval j⁻¹ q)
    (hQc : ∀ i, ∃ p q : K[X], q.coeff 0 ≠ 0 ∧ Q.coeff i = aeval j⁻¹ p / aeval j⁻¹ q)
    {x : F} (hx : P.eval x = 0) (hx' : Q.eval x⁻¹ = 0) : v.ord x = 0 := by
  obtain ⟨hu, hu1⟩ := inv_mem_and_valuation_lt_one_of_not_mem v hj
  have hx0 := v.ord_nonneg_of_mem (mem_of_monic_of_coeff_eq_aeval_div v hu hu1 hP hPc hx)
  have hinv0 := v.ord_nonneg_of_mem (mem_of_monic_of_coeff_eq_aeval_div v hu hu1 hQ hQc hx')
  rw [v.ord_inv] at hinv0
  exact le_antisymm (neg_nonneg.mp hinv0) hx0

end ModularCurve.Ws49.N3

end

open Polynomial in
theorem
  _root_.AlgebraicCurve.Place.ord_eq_zero_of_not_mem_of_eval_monic_eq_zero_of_coeff_eq_aeval_inv_div
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : AlgebraicCurve.Place K F) {j : F} (hj : j ∉ v.toValuationSubring)
    {P Q : F[X]} (hP : P.Monic) (hQ : Q.Monic)
    (hPc : ∀ i, ∃ p q : K[X], q.coeff 0 ≠ 0 ∧ P.coeff i = aeval j⁻¹ p / aeval j⁻¹ q)
    (hQc : ∀ i, ∃ p q : K[X], q.coeff 0 ≠ 0 ∧ Q.coeff i = aeval j⁻¹ p / aeval j⁻¹ q)
    {x : F} (hx : P.eval x = 0) (hx' : Q.eval x⁻¹ = 0) :
    v.ord x = 0 :=
  ModularCurve.Ws49.N3.ord_eq_zero_of_not_mem v hj hP hQ hPc hQc hx hx'
end Place_ord_eq_zero_of_not_mem_of_eval_monic_eq_zero_of_coeff_eq_aeval_inv_div
end AlgebraicCurves.Places.Proofs
end ProofImplementation
