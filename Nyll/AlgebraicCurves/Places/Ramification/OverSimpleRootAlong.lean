/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Residue.FiniteResidueFieldFiniteDimensional
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Divisors.Norm.NormFormulaAlongSeparableAlong
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.SeparableAlongCharZero

import Nyll.ValuedFieldTheory.Valuation.HenselLemma

/-! # A unique degree-one place above a simple residue root -/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Exists_place_over_of_simple_root_along
open AlgebraicCurve Polynomial

namespace S09SR

theorem eq_singleton_of_sum_eq_one {ι : Type*} (S : Finset ι) (g : ι → ℕ) (hg : ∀ x ∈ S, 1 ≤ g x)
    (h : ∑ x ∈ S, g x = 1) : ∃ a, S = {a} ∧ g a = 1 := by
  classical
  obtain ⟨a, ha, nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h.trans_ne one_ne_zero)
  have split := (Finset.add_sum_erase S g ha).trans h
  have rest : ∑ i ∈ S.erase a, g i = 0 := by omega
  refine ⟨a, ?_, by omega⟩
  ext i
  rw [Finset.mem_singleton]
  refine ⟨fun hi => ?_, fun eq => eq.symm ▸ ha⟩
  by_contra other
  have zero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Nat.zero_le (g j))).mp rest i
    (Finset.mem_erase.mpr ⟨other, hi⟩)
  exact (Nat.ne_of_gt (hg i hi)) zero

section OnePlace

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem ord_coe_eq_zero_of_isUnit (v : Place K F) {u : v.toValuationSubring} (hu : IsUnit u) :
    ((u : F) ≠ 0) ∧ v.ord (u : F) = 0 := by
  obtain ⟨u, rfl⟩ := hu
  exact ⟨fun h => u.ne_zero (Subtype.ext h), v.ord_coe_unit u⟩

theorem ord_add_eq_zero (w : Place K F) {u z : F} (hu0 : u ≠ 0) (hu : w.ord u = 0)
    (humem : u ∈ w.toValuationSubring) (hz : z ∈ w.toValuationSubring) (hzpos : z = 0 ∨ 0 < w.ord
      z) :
    u + z ≠ 0 ∧ w.ord (u + z) = 0 := by
  let a : w.toValuationSubring := ⟨u, humem⟩
  let b : w.toValuationSubring := ⟨z, hz⟩
  have first : IsUnit a := by
    apply IsLocalRing.notMem_maximalIdeal.mp
    intro h
    exact ((w.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos humem).mp h).elim hu0
      (fun pos => pos.ne hu.symm)
  have second : IsLocalRing.residue w.toValuationSubring b = 0 :=
    (IsLocalRing.residue_eq_zero_iff _).mpr
      ((w.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos hz).mpr hzpos)
  apply ord_coe_eq_zero_of_isUnit w (u := a + b)
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_add, second, add_zero]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr first

theorem exists_taylor (v : Place K F) (Q : Polynomial v.toValuationSubring) (b :
  v.toValuationSubring) :
    ∃ S : Polynomial v.toValuationSubring,
      Q - C (Q.eval b) = (X - C b) * S ∧ S.eval b = Q.derivative.eval b := by
  refine ⟨Q /ₘ (X - C b), ?_,
    ValuationTheory.DiscreteValuationField.divByMonic_X_sub_C_eval_eq_derivative_eval Q b⟩
  rw [X_sub_C_mul_divByMonic_eq_sub_modByMonic, modByMonic_X_sub_C_eq_C_eval]

end OnePlace

section Engine

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
  [Algebra F F'] [IsScalarTower K F F']

omit [Algebra K F'] [IsScalarTower K F F'] in
theorem aeval_taylor (v : Place K F) {Q S : Polynomial v.toValuationSubring} {b :
  v.toValuationSubring}
    (hS : Q - C (Q.eval b) = (X - C b) * S) (x : F') :
    aeval x (Q.map (algebraMap v.toValuationSubring F)) - algebraMap F F' ((Q.eval b :
      v.toValuationSubring) : F)
      = (x - algebraMap F F' (b : F)) * aeval x (S.map (algebraMap v.toValuationSubring F)) := by
  have eq := congrArg (Polynomial.map (algebraMap v.toValuationSubring F)) hS
  rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, map_C] at eq
  have result := congrArg (aeval x) eq
  rw [_root_.map_sub, _root_.map_mul, _root_.map_sub, aeval_X, aeval_C, aeval_C] at result
  exact result

variable [Algebra.IsIntegral F F']

theorem algebraMap_mem_of_restrict_eq {w : Place K F'} {v : Place K F} (hw : w.restrict F = v)
    (r : v.toValuationSubring) : algebraMap F F' (r : F) ∈ w.toValuationSubring := by
  subst v
  exact (Place.restrictInclusion F w r).property

private theorem evaluate_in_ring (w : Place K F')
    (S : Polynomial (w.restrict F).toValuationSubring) (a : w.toValuationSubring) :
    algebraMap w.toValuationSubring F' (eval₂ (Place.restrictInclusion F w) a S) =
      aeval (a : F') (S.map (algebraMap (w.restrict F).toValuationSubring F)) := by
  rw [aeval_def, eval₂_map]
  exact hom_eval₂ _ _ _ _

theorem aeval_mem_of_restrict_eq {w : Place K F'} {v : Place K F} (hw : w.restrict F = v)
    (S : Polynomial v.toValuationSubring) {x : F'} (hxmem : x ∈ w.toValuationSubring) :
    aeval x (S.map (algebraMap v.toValuationSubring F)) ∈ w.toValuationSubring := by
  subst v
  rw [← evaluate_in_ring w S ⟨x, hxmem⟩]
  exact (eval₂ (Place.restrictInclusion F w) ⟨x, hxmem⟩ S).property

theorem root_mem_of_restrict_eq {w : Place K F'} {v : Place K F} (hw : w.restrict F = v)
    {Q : Polynomial v.toValuationSubring} (hQ : Q.Monic) {x : F'}
    (hx : aeval x (Q.map (algebraMap v.toValuationSubring F)) = 0) : x ∈ w.toValuationSubring := by
  subst v
  let j := Place.restrictInclusion F w
  apply w.mem_toValuationSubring_of_isIntegral
  refine ⟨Q.map j, hQ.map j, ?_⟩
  rw [eval₂_map]
  rw [aeval_def, eval₂_map] at hx
  exact hx

theorem ord_sub_eq_ramificationIndex_mul (v : Place K F) (Q : Polynomial v.toValuationSubring)
    {x : F'} (hx : aeval x (Q.map (algebraMap v.toValuationSubring F)) = 0)
    (b : v.toValuationSubring) (hsimple : IsUnit (Q.derivative.eval b))
    {w : Place K F'} (hw : w.restrict F = v) (hxb : 0 < w.ord (x - algebraMap F F' (b : F))) :
    w.ord (x - algebraMap F F' (b : F))
      = Place.ramificationIndex (F := F) w * v.ord ((Q.eval b : v.toValuationSubring) : F) := by
  subst v
  let V := w.toValuationSubring
  let j := Place.restrictInclusion F w
  let d := x - algebraMap F F' (b : F)
  have nz : d ≠ 0 := by
    intro h
    change 0 < w.ord d at hxb
    rw [h, w.ord_zero] at hxb
    exact (lt_irrefl _) hxb
  have hd : d ∈ V := w.integral_iff_order.mpr hxb.le
  have member : x ∈ V := by
    have add : d + (j b : F') = x := sub_add_cancel _ _
    rw [← add]
    exact add_mem hd (j b).property
  let a : V := ⟨x, member⟩
  let r := IsLocalRing.residue V
  have same : r a = r (j b) := by
    rw [← sub_eq_zero, ← map_sub]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr
      ((w.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos hd).mpr (.inr hxb))
  obtain ⟨S, factor, derivative⟩ := exists_taylor (w.restrict F) Q b
  -- The slope is a unit because its residue at a agrees with its residue at b.
  have slope : IsUnit (eval₂ j a S) := by
    have unit : IsUnit (r (j (S.eval b))) := by
      rw [derivative]
      exact (hsimple.map j).map r
    have mapped : r (j (S.eval b)) = eval₂ (r.comp j) (r (j b)) S := by
      exact (eval₂_at_apply (p := S) (r.comp j) b).symm
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    change r (eval₂ j a S) ≠ 0
    rw [hom_eval₂, same, ← mapped]
    exact unit.ne_zero
  obtain ⟨sn, so⟩ := ord_coe_eq_zero_of_isUnit w slope
  have identity := aeval_taylor (w.restrict F) factor x
  rw [hx, zero_sub, ← evaluate_in_ring w S a] at identity
  have orders := congrArg w.ord identity
  erw [Place.ord_neg, w.ord_restrict (F := F), w.ord_mul nz sn, so, add_zero] at orders
  exact orders.symm

variable [Module.Finite F F'] [HasPrincipalDivisors K F']

theorem exists_place_of_simple_root (H : Divisor.PushforwardNormFormula K F F') (v : Place K F)
    {Q : Polynomial v.toValuationSubring} (hQ : Q.Monic) {x : F'}
    (hx : aeval x (Q.map (algebraMap v.toValuationSubring F)) = 0)
    (b : v.toValuationSubring) (hroot : 0 < v.ord ((Q.eval b : v.toValuationSubring) : F))
    (hsimple : IsUnit (Q.derivative.eval b))
    (hnorm : v.ord (Algebra.norm F (x - algebraMap F F' (b : F))) = v.ord ((Q.eval b :
      v.toValuationSubring) : F)) :
    ∃ w₀ : Place K F', w₀.restrict F = v ∧ 0 < w₀.ord (x - algebraMap F F' (b : F)) ∧
      Place.ramificationIndex (F := F) w₀ = 1 ∧ w₀.inertiaDeg F = 1 ∧
      ∀ w : Place K F', w.restrict F = v → 0 < w.ord (x - algebraMap F F' (b : F)) → w = w₀ := by
  classical
  let y := x - algebraMap F F' (b : F)
  let n := v.ord ((Q.eval b : v.toValuationSubring) : F)
  have nonzero : y ≠ 0 := by
    intro zero
    change v.ord (Algebra.norm F y) = n at hnorm
    rw [zero, Algebra.norm_zero, v.ord_zero] at hnorm
    exact hroot.ne hnorm
  obtain ⟨D, value, _⟩ := HasPrincipalDivisors.exists_divisor (K := K) y nonzero
  let S := D.support.filter (fun w => w.restrict F = v)
  have support (w : Place K F') : w ∈ S ↔ w.restrict F = v ∧ 0 < w.ord y := by
    rw [show S = D.support.filter (fun w => w.restrict F = v) from rfl,
      Finset.mem_filter, Finsupp.mem_support_iff, value, and_comm]
    refine and_congr_right fun base => ?_
    have regular : y ∈ w.toValuationSubring :=
      sub_mem (root_mem_of_restrict_eq base hQ hx) (algebraMap_mem_of_restrict_eq base b)
    exact ⟨fun ne => lt_of_le_of_ne (w.ord_nonneg_of_mem regular) ne.symm, fun pos => pos.ne'⟩
  let weight (w : Place K F') := w.ramificationIndex F * w.inertiaDeg F
  have total : ∑ w ∈ S, weight w = 1 := by
    apply Int.ofNat_inj.mp
    apply mul_left_cancel₀ hroot.ne'
    rw [Nat.cast_one, mul_one, Nat.cast_sum, Finset.mul_sum]
    have norm := (H y nonzero D value v).trans hnorm
    rw [Divisor.pushforward_apply, ← Finset.sum_filter] at norm
    refine Eq.trans (Finset.sum_congr rfl ?_) norm
    intro w member
    obtain ⟨base, pos⟩ := (support w).mp member
    rw [value, ord_sub_eq_ramificationIndex_mul v Q hx b hsimple base pos]
    unfold weight
    rw [Nat.cast_mul, ← mul_assoc, mul_comm _ (w.ramificationIndex F : ℤ)]
  obtain ⟨a, single, one⟩ := eq_singleton_of_sum_eq_one S weight
    (fun w _ => Nat.mul_pos (w.ramificationIndex_pos (F := F))
      (w.inertiaDeg_pos_of_finiteDimensional (F := F))) total
  have characterization (w : Place K F') : w = a ↔ w.restrict F = v ∧ 0 < w.ord y := by
    rw [← support, single, Finset.mem_singleton]
  obtain ⟨base, pos⟩ := (characterization a).mp rfl
  exact ⟨a, base, pos, Nat.eq_one_of_mul_eq_one_right one, Nat.eq_one_of_mul_eq_one_left one,
    fun w res positive => (characterization w).mpr ⟨res, positive⟩⟩

end Engine

section Along

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [CharZero F]
  [HasPrincipalDivisors K F']

theorem exists_place_of_simple_root_along (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hfin :
  FiniteAlong K φ)
    (v : Place K F) {Q : Polynomial v.toValuationSubring} (hQ : Q.Monic) {x : F'}
    (hx : (Q.map (algebraMap v.toValuationSubring F)).eval₂ φ.toRingHom x = 0)
    (b : v.toValuationSubring) (hroot : 0 < v.ord ((Q.eval b : v.toValuationSubring) : F))
    (hsimple : IsUnit (Q.derivative.eval b))
    (hnorm :
      let _ : Algebra F F' := algebraAlong φ
      v.ord (Algebra.norm F (x - φ (b : F))) =
        v.ord ((Q.eval b : v.toValuationSubring) : F)) :
    ∃ w₀ : Place K F', w₀.restrictAlong φ hφ = v ∧ 0 < w₀.ord (x - φ (b : F)) ∧
      w₀.ramificationIndexAlong φ = 1 ∧ w₀.inertiaDegAlong φ hφ = 1 ∧
      ∀ w : Place K F', w.restrictAlong φ hφ = v → 0 < w.ord (x - φ (b : F)) → w = w₀ := by
  let : Algebra F F' := algebraAlong φ
  have : Module.Finite F F' := hfin
  have : IsScalarTower K F F' := isScalarTower_along φ
  exact exists_place_of_simple_root
    (normFormulaAlong_of_separableAlong φ hfin (separableAlong_of_charZero φ hφ))
    v hQ (x := x) hx b hroot hsimple hnorm

end Along

end S09SR

theorem _root_.AlgebraicCurve.exists_place_over_of_simple_root_along {K F F' : Type*} [Field K]
  [Field F] [Field F'] [Algebra K F] [Algebra K F'] [CharZero F] [HasPrincipalDivisors K F'] (φ : F
  →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (hfin : FiniteAlong K φ) (v : Place K F) {Q : Polynomial
  v.toValuationSubring} (hQ : Q.Monic) {x : F'} (hx : (Q.map (algebraMap v.toValuationSubring
  F)).eval₂ φ.toRingHom x = 0) (b : v.toValuationSubring) (hroot : 0 < v.ord ((Q.eval b :
  v.toValuationSubring) : F)) (hsimple : IsUnit ((Polynomial.derivative Q).eval b))
  (hnorm :
    let _ : Algebra F F' := algebraAlong φ
    v.ord (Algebra.norm F (x - φ (b : F))) =
      v.ord ((Q.eval b : v.toValuationSubring) : F)) :
    ∃ w₀ : Place K F', w₀.restrictAlong φ hφ = v ∧ 0 < w₀.ord (x - φ (b : F)) ∧
      w₀.ramificationIndexAlong φ = 1 ∧ w₀.inertiaDegAlong φ hφ = 1 ∧
      ∀ w : Place K F', w.restrictAlong φ hφ = v → 0 < w.ord (x - φ (b : F)) → w = w₀ := by
  exact S09SR.exists_place_of_simple_root_along φ hφ hfin v hQ hx b hroot hsimple hnorm
end AlgebraicCurves.Places.Proofs.Exists_place_over_of_simple_root_along
end ProofImplementation

open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
