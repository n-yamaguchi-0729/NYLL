/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.Subring.Integral.NormalizedPolynomial
public import Nyll.SchemeTheory.RingTheory.Polynomial.MultisetLinearFactorNormalization
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr.Core
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring.RingNF
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.Integers

/-!
# Valuation Subring exists eq algebra Map of forall valuation Subring mul aeval mem
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Valuations.Proofs
namespace ValuationSubring_exists_eq_algebraMap_of_forall_valuationSubring_mul_aeval_mem

open IsLocalRing Polynomial

namespace E1Sol

open ValuationSubring.NormalizedPolynomial

variable {L : Type*} [Field L] (A : ValuationSubring L)

section Field

variable {F : Type*} [Field F] [Algebra L F]

omit A in
private theorem valuation_algebraMap_eq_one (V : ValuationSubring F)
    (hV : ∀ c : L, algebraMap L F c ∈ V) {c : L} (hc : c ≠ 0) :
    V.valuation (algebraMap L F c) = 1 := by
  let : V.valuation.IsTrivialOn L :=
    Valuation.IsTrivialOn.of_le_one V.valuation fun a => (V.valuation_le_one_iff _).mpr (hV a)
  exact Valuation.IsTrivialOn.eq_one c hc

omit A in
theorem valuation_algebraMap_le_one (V : ValuationSubring F) (hV : ∀ c : L, algebraMap L F c ∈ V)
    (c : L) : V.valuation (algebraMap L F c) ≤ 1 :=
  (V.valuation_le_one_iff _).mpr (hV c)

omit A in
private theorem map_eval_eq_eval_map {R S : Type*} [Semiring R] [Semiring S]
    (i : R →+* S) (p : R[X]) (x : R) : i (p.eval x) = (p.map i).eval (i x) :=
  (eval₂_at_apply (p := p) i x).symm.trans (eval_map (p := p) (f := i) (i x)).symm

omit A in
private theorem lifted_eval_eq_aeval (V : ValuationSubring F)
    (i : L →+* V) (hi : V.subtype.comp i = algebraMap L F) (p : L[X]) (x : V) :
    (((p.map i).eval x : V) : F) = aeval (x : F) p := by
  change V.subtype ((p.map i).eval x) = _
  rw [map_eval_eq_eval_map V.subtype, Polynomial.map_map, hi, eval_map, aeval_def,
    ValuationSubring.subtype_apply]

omit A [Algebra L F] in
private theorem reduced_lifted_eval (V : ValuationSubring F)
    (i : L →+* V) (p : L[X]) (x : V) :
    residue V ((p.map i).eval x) = (p.map ((residue V).comp i)).eval (residue V x) := by
  rw [map_eval_eq_eval_map (residue V), Polynomial.map_map]

omit A in
/-- Evaluating at two elements with the same residue gives the same reduced value. -/
private theorem valuation_aeval_eq_one_of_congruent (V : ValuationSubring F)
    (hV : ∀ c : L, algebraMap L F c ∈ V) {g : F} (hg : g ∈ V) {c : L}
    (hgc : V.valuation (g - algebraMap L F c) < 1) {t : L[X]} (ht : t.eval c ≠ 0) :
    V.valuation (aeval g t) = 1 := by
  let i : L →+* V := (algebraMap L F).codRestrict V.toSubring hV
  let x : V := ⟨g, hg⟩
  have hred : residue V x = residue V (i c) := by
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact (V.valuation_lt_one_iff (x - i c)).mpr hgc
  rw [← lifted_eval_eq_aeval V i rfl t x]
  apply (V.valuation_eq_one_iff _).mp
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [reduced_lifted_eval V i, hred]
  let j := (residue V).comp i
  change (t.map j).eval (j c) ≠ 0
  rw [← map_eval_eq_eval_map j t c]
  simpa only [map_zero] using ((residue V).comp i).injective.ne ht

theorem valuation_aeval_eq_one_of_lt (V : ValuationSubring F) (hV : ∀ c : L, algebraMap L F c ∈ V)
    {g : F} (hg : V.valuation g < 1) {t : L[X]} (ht : IsGood A t) :
    V.valuation (aeval g t) = 1 := by
  apply valuation_aeval_eq_one_of_congruent V hV ((V.valuation_le_one_iff _).mp hg.le) (c := 0)
  · simpa only [map_zero, sub_zero] using hg
  · rw [← coeff_zero_eq_eval_zero]
    exact ht.coeff_zero_ne A

theorem valuation_aeval_eq_one_of_sub_lt (V : ValuationSubring F)
    (hV : ∀ c : L, algebraMap L F c ∈ V) {g : F} {c : L} (hc : A.valuation c < 1)
    (hgc : V.valuation (g - algebraMap L F c) < 1) {t : L[X]} (ht : IsGood A t) :
    V.valuation (aeval g t) = 1 := by
  have hg : g ∈ V := by
    have hsub : g - algebraMap L F c ∈ V := (V.valuation_le_one_iff _).mp hgc.le
    simpa only [sub_add_cancel] using add_mem hsub (hV c)
  apply valuation_aeval_eq_one_of_congruent V hV hg hgc
  intro hzero
  have hval := ht.valuation_eval_eq_one A hc
  rw [hzero, map_zero] at hval
  exact zero_ne_one hval

theorem mem_of_forall [IsAlgClosed L] {f : F} (hf : Transcendental L f) {t t' : L[X]}
    (ht : IsGood A t) (ht' : IsGood A t') {x : F}
    (hx : ∀ V : ValuationSubring F, (∀ c : L, algebraMap L F c ∈ V) → f ∈ V → x * aeval f t ∈ V)
    (hx' : ∀ V : ValuationSubring F, (∀ c : L, algebraMap L F c ∈ V) → f⁻¹ ∈ V →
      x * aeval f⁻¹ t' ∈ V)
    (V : ValuationSubring F) (hV : ∀ c : L, algebraMap L F c ∈ V) : x ∈ V := by
  have clear_unit (a : F) (ha : V.valuation a = 1) (hm : x * a ∈ V) : x ∈ V := by
    have hi : a⁻¹ ∈ V := V.mem_of_valuation_le_one _ (by rw [map_inv₀, ha, inv_one])
    have ha0 : a ≠ 0 := fun e ↦ zero_ne_one (by simpa only [e, map_zero] using ha)
    rw [← mul_inv_cancel_right₀ ha0 x]
    exact mul_mem hm hi
  by_cases hsmall : V.valuation f < 1
  · exact clear_unit _ (valuation_aeval_eq_one_of_lt A V hV hsmall ht)
      (hx V hV (V.mem_of_valuation_le_one _ hsmall.le))
  by_cases hlarge : 1 < V.valuation f
  · have hsmall' : V.valuation f⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hlarge
    exact clear_unit _ (valuation_aeval_eq_one_of_lt A V hV hsmall' ht')
      (hx' V hV (V.mem_of_valuation_le_one _ hsmall'.le))
  have hunit : V.valuation f = 1 := le_antisymm (le_of_not_gt hlarge) (le_of_not_gt hsmall)
  have hfV : f ∈ V := V.mem_of_valuation_le_one _ hunit.le
  have hfiV : f⁻¹ ∈ V := V.mem_of_valuation_le_one _ (by rw [map_inv₀, hunit, inv_one])
  let i : L →+* V := (algebraMap L F).codRestrict V.toSubring hV
  let a : V := ⟨f, hfV⟩
  let j := (residue V).comp i
  by_cases hr : (t.map j).IsRoot (residue V a)
  · obtain ⟨c, hc⟩ :=
      (IsAlgClosed.splits t).mem_range_of_isRoot (ht.ne_zero A) hr
    have hct : t.IsRoot c := by
      change t.eval c = 0
      apply j.injective
      rw [map_zero, map_eval_eq_eval_map]
      exact hc.symm ▸ hr
    have hcInvA : A.valuation c⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ (ht.one_lt_valuation_of_isRoot A hct)
    have hround : V.valuation (f - algebraMap L F c) < 1 := by
      apply (V.valuation_lt_one_iff (a - i c)).mp
      rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
      exact hc.symm
    have hc0 : c ≠ 0 := by
      intro hz
      rw [hz, map_zero, sub_zero, hunit] at hround
      exact (lt_irrefl _) hround
    have hvalc := valuation_algebraMap_eq_one V hV hc0
    have hprod : V.valuation (algebraMap L F c * f) = 1 := by rw [map_mul, hvalc, hunit, one_mul]
    have hf0 : f ≠ 0 := fun h ↦ hf (h ▸ isAlgebraic_zero)
    have hdiff : V.valuation (f⁻¹ - algebraMap L F c⁻¹) < 1 := by
      have hidentity : f⁻¹ - algebraMap L F c⁻¹ =
          -(f - algebraMap L F c) * (algebraMap L F c * f)⁻¹ := by
        rw [map_inv₀]
        have hcL : algebraMap L F c ≠ 0 := (map_ne_zero_iff _ (algebraMap L F).injective).2 hc0
        field_simp [hf0, hcL]
        ring
      rwa [hidentity, map_mul, Valuation.map_neg, map_inv₀, hprod, inv_one, mul_one]
    exact clear_unit _ (valuation_aeval_eq_one_of_sub_lt A V hV hcInvA hdiff ht') (hx' V hV hfiV)
  · apply clear_unit _ ?_ (hx V hV hfV)
    rw [← lifted_eval_eq_aeval V i rfl t a]
    apply (V.valuation_eq_one_iff _).mp
    apply (residue_ne_zero_iff_isUnit _).mp
    rwa [reduced_lifted_eval V i]

omit A in
theorem exists_eq_algebraMap_of_forall_mem [IsAlgClosed L] {x : F}
    (hx : ∀ V : ValuationSubring F, (∀ c : L, algebraMap L F c ∈ V) → x ∈ V) :
    ∃ c : L, x = algebraMap L F c := by
  let φ := algebraMap L F
  let R := φ.range
  let : Algebra L R := φ.rangeRestrict.toAlgebra
  have : IsScalarTower L R F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral L R :=
    ⟨φ.rangeRestrict.isIntegral_of_surjective φ.rangeRestrict_surjective⟩
  have : IsIntegrallyClosedIn R F := Subring.isIntegrallyClosedIn_iff.mpr fun y hy ↦ by
    have hyL : IsIntegral L y := isIntegral_trans y hy
    have hr : ((minpoly L y).map φ).IsRoot y := by
      change ((minpoly L y).map φ).eval y = 0
      rw [eval_map, ← aeval_def, minpoly.aeval]
    exact (IsAlgClosed.splits _).mem_range_of_isRoot (minpoly.ne_zero hyL) hr
  have hxR : x ∈ R := by
    by_contra hn
    obtain ⟨V, hRV, hnV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hn
    exact hnV (hx V fun c ↦ hRV ⟨c, rfl⟩)
  obtain ⟨c, hc⟩ := hxR
  exact ⟨c, hc.symm⟩

end Field

end E1Sol

open E1Sol in
theorem _root_.ValuationSubring.exists_eq_algebraMap_of_forall_valuationSubring_mul_aeval_mem
    {L : Type*} [Field L] [IsAlgClosed L] (A : ValuationSubring L)
    {F : Type*} [Field F] [Algebra L F] {f : F} (hf : Transcendental L f)
    (t t' : L[X])
    (ht : A.valuation (t.coeff 0) = 1 ∧ ∀ j, j ≠ 0 → A.valuation (t.coeff j) < 1)
    (ht' : A.valuation (t'.coeff 0) = 1 ∧ ∀ j, j ≠ 0 → A.valuation (t'.coeff j) < 1)
    (x : F)
    (hx : ∀ V : ValuationSubring F, (∀ c : L, algebraMap L F c ∈ V) → f ∈ V → x * aeval f t ∈ V)
    (hx' : ∀ V : ValuationSubring F, (∀ c : L, algebraMap L F c ∈ V) → f⁻¹ ∈ V →
      x * aeval f⁻¹ t' ∈ V) :
    ∃ c : L, x = algebraMap L F c :=
  exists_eq_algebraMap_of_forall_mem (mem_of_forall A hf ht ht' hx hx')
end ValuationSubring_exists_eq_algebraMap_of_forall_valuationSubring_mul_aeval_mem
end AlgebraicCurves.Valuations.Proofs
end ProofImplementation
