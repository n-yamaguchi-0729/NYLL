/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Polynomial.BivariateGaussMinpoly
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Evaluation.BivariateEvaluation
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.NormTrace.OrdNormEqSumFiberOverSeparable
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
public import Nyll.SchemeTheory.RingTheory.NormIdentities
public import Nyll.AlgebraicCurves.Places.ValuationRings.MemToValuationSubringEvalEvalEqZero
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Algebra.CharP.Algebra
import Mathlib.FieldTheory.Separable

import Nyll.ValuedFieldTheory.Valuation.ComapResidueCharacteristic
import Nyll.AlgebraicCurves.Places.Ramification.InertiaDegEqOneIsRational

/-! # A simple root on a separated fibre

Divide out the known root in the local ring. The value of the quotient at
the lifted residue is a unit by the norm count. After reduction this value
is precisely the derivative.
-/

@[expose] public section

open AlgebraicCurve AlgebraicCurve.Place Polynomial
open scoped Polynomial.Bivariate

namespace AlgebraicCurves.Places.Proofs.SeparableDerivativeNonvanishing
namespace AlgebraicCurve.Place

private theorem quotient_value_ne_zero {K F : Type*} [Field K] [Field F] [Algebra K F]
    (Q : Place K F) (hv : Q.IsRational) (d u : Q.toValuationSubring)
    (nz : (d : F) ≠ 0) (vanishes : Q.regularEvaluation hv d = 0)
    {m : ℕ} (pos : 1 ≤ m)
    (count : (m : ℤ) * Q.ord ((d : F) * (u : F)) = Q.ord (d : F)) :
    Q.regularEvaluation hv u ≠ 0 := by
  have hd : 0 < Q.ord (d : F) :=
    ((Q.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos d.property).mp
      ((Q.regularEvaluation_eq_zero hv d).mp vanishes)).resolve_left nz
  have unitNZ : (u : F) ≠ 0 := by
    intro hu
    rw [hu, mul_zero, Q.ord_zero, mul_zero] at count
    exact hd.ne count
  apply Q.evalAt_ne_zero hv unitNZ
  rw [Q.ord_mul nz unitNZ] at count
  have nonneg := Q.ord_nonneg_of_mem u.property
  have bound : Q.ord (d : F) + Q.ord (u : F) ≤ Q.ord (d : F) := by
    exact (le_mul_of_one_le_left (add_nonneg hd.le nonneg)
      (show (1 : ℤ) ≤ m by exact_mod_cast pos)).trans_eq count
  omega

theorem rf_local {K F : Type*} [Field K] [Field F] [Algebra K F]
    (Q : Place K F) (hv : Q.IsRational) {z y : F}
    (hzQ : z ∈ Q.toValuationSubring) (hyQ : y ∈ Q.toValuationSubring)
    (G : Polynomial (Polynomial K))
    (hG : (G.map (Polynomial.mapRingHom (algebraMap K F))).evalEval z y = 0)
    (hyne : y - algebraMap K F (Q.evalAt y) ≠ 0)
    (m : ℕ) (hm1 : 1 ≤ m)
    (hcount : (m : ℤ) * Q.ord ((G.map (Polynomial.mapRingHom (algebraMap K F))).evalEval z
        (algebraMap K F (Q.evalAt y))) = Q.ord (y - algebraMap K F (Q.evalAt y))) :
    (Polynomial.derivative G).evalEval (Q.evalAt z) (Q.evalAt y) ≠ 0 := by
  let R := Q.toValuationSubring
  let a : R := ⟨z, hzQ⟩
  let b : R := ⟨y, hyQ⟩
  let c := algebraMap K R (Q.evalAt y)
  let P := (G.map (mapRingHom (algebraMap K R))).map (evalRingHom a)
  have root : P.IsRoot b := by
    change P.eval b = 0
    rw [← ZeroMemClass.coe_eq_zero]
    unfold P
    rw [map_evalRingHom_eval, Q.coe_evalEval]
    exact hG
  obtain ⟨H, factor⟩ := dvd_iff_isRoot.mpr root
  have reduced : Q.regularEvaluation hv (c - b) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr (Q.evalAt_algebraMap _)
  have d_ne : ((c - b : R) : F) ≠ 0 := by
    change algebraMap K F (Q.evalAt y) - y ≠ 0
    exact sub_ne_zero.mpr (sub_ne_zero.mp hyne).symm
  have ratio : (m : ℤ) * Q.ord (((c - b : R) : F) * ((H.eval c : R) : F)) =
      Q.ord ((c - b : R) : F) := by
    have value : (((c - b) * H.eval c : R) : F) =
        (G.map (mapRingHom (algebraMap K F))).evalEval z (algebraMap K F (Q.evalAt y)) := by
      have eq : (c - b) * H.eval c = P.eval c := by
        rw [factor, eval_mul, eval_sub, eval_X, eval_C]
      rw [eq]
      unfold P
      rewrite [map_evalRingHom_eval, Q.coe_evalEval]
      rfl
    change (m : ℤ) * Q.ord (((c - b) * H.eval c : R) : F) =
      Q.ord (algebraMap K F (Q.evalAt y) - y)
    rw [value, ← neg_sub, Q.ord_neg]
    exact hcount
  have unit := quotient_value_ne_zero Q hv (c - b) (H.eval c) d_ne reduced hm1 ratio
  have deriv : Q.regularEvaluation hv (P.derivative.eval c) =
      (Polynomial.derivative G).evalEval (Q.evalAt z) (Q.evalAt y) := by
    change Q.evalAt ((P.derivative.eval c : R) : F) = _
    unfold P
    rw [derivative_map, map_evalRingHom_eval, derivative_map, Q.coe_evalEval]
    change Q.evalAt (((derivative G).map (mapRingHom (algebraMap K F))).evalEval z
      (algebraMap K F (Q.evalAt y))) = _
    rw [Q.evalAt_evalEval hv _ hzQ (Q.algebraMap_mem' _), Q.evalAt_algebraMap]
  rw [← deriv, factor, derivative_mul, derivative_sub, derivative_X, derivative_C,
    sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, map_add, map_mul,
    reduced, zero_mul, add_zero]
  exact unit

theorem rf_degenerate {K F₀ F : Type*} [Field K] [Field F₀] [Field F]
    [Algebra K F₀] [Algebra K F] [Algebra F₀ F] [IsScalarTower K F₀ F]
    (zz : F₀) (hzz : Transcendental K zz) (y : F)
    (G : Polynomial (Polynomial K)) (hGirr : Irreducible G)
    (hG : (G.map (Polynomial.mapRingHom (algebraMap K F))).evalEval (algebraMap F₀ F zz) y = 0)
    (Q : Place K F) (hyc : y = algebraMap K F (Q.evalAt y)) :
    (Polynomial.derivative G).evalEval (Q.evalAt (algebraMap F₀ F zz)) (Q.evalAt y) ≠ 0 := by
  let k := Q.evalAt y
  have tr : Transcendental K (algebraMap F₀ F zz) :=
    (transcendental_algebraMap_iff (algebraMap F₀ F).injective).mpr hzz
  have root : G.IsRoot (C k) := by
    change G.eval (C k) = 0
    apply (transcendental_iff_injective.mp tr)
    rw [map_zero, aeval_def, ← eval_map, ← map_mapRingHom_eval_map, Polynomial.map_C]
    change (G.map (mapRingHom (algebraMap K F))).evalEval (algebraMap F₀ F zz)
      (algebraMap K F (Q.evalAt y)) = 0
    rw [← hyc, hG]
  obtain ⟨H, factor⟩ := dvd_iff_isRoot.mpr root
  have unit : IsUnit H :=
    (hGirr.isUnit_or_isUnit factor).resolve_left (not_isUnit_X_sub_C (C k))
  let x := Q.evalAt (algebraMap F₀ F zz)
  have value : H.evalEval x k ≠ 0 := (unit.map (evalEvalRingHom x k)).ne_zero
  change (derivative G).evalEval x k ≠ 0
  rw [factor, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
    evalEval_add, evalEval_mul, evalEval_sub, evalEval_X, evalEval_C, eval_C, sub_self,
    zero_mul, add_zero]
  exact value

section tower
variable {K F₀ F : Type*} [Field K] [Field F₀] [Field F]
  [Algebra K F₀] [Algebra K F] [Algebra F₀ F] [IsScalarTower K F₀ F]

theorem rf_fibre_value [FiniteDimensional F₀ F] [Algebra.IsSeparable F₀ F]
    (zz : F₀) (Q : Place K F) (hzQ : algebraMap F₀ F zz ∈ Q.toValuationSubring)
    (he : Q.ord (algebraMap F₀ F zz - algebraMap K F (Q.evalAt (algebraMap F₀ F zz))) = 1)
    {w : Place K F} (hwrat : w.IsRational) (hw : w ∈ (Q.restrict F₀).fiberOver F) :
    algebraMap F₀ F zz ∈ w.toValuationSubring ∧
      w.evalAt (algebraMap F₀ F zz) = Q.evalAt (algebraMap F₀ F zz) := by
  let x := algebraMap F₀ F zz
  let c := Q.evalAt x
  let t := zz - algebraMap K F₀ c
  have lift : algebraMap F₀ F t = x - algebraMap K F c := by
    rewrite [show t = zz - algebraMap K F₀ c from rfl, map_sub, ← IsScalarTower.algebraMap_apply]
    rfl
  have same := congrArg Place.toValuationSubring ((mem_fiberOver _).mp hw)
  rw [restrict_toValuationSubring, restrict_toValuationSubring] at same
  have hx : x ∈ w.toValuationSubring := by
    change zz ∈ w.toValuationSubring.comap (algebraMap F₀ F)
    rw [same]
    exact hzQ
  have vanish : x - algebraMap K F c ∈ w.toValuationSubring.nonunits := by
    rw [← lift, ← ValuationSubring.mem_nonunits_comap_iff, same,
      ValuationSubring.mem_nonunits_comap_iff, lift]
    have mem := sub_mem hzQ (Q.algebraMap_mem' c)
    exact (Q.toValuationSubring.coe_mem_nonunits_iff (a := ⟨_, mem⟩)).mpr
      ((Q.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos mem).mpr (.inr
        (lt_of_lt_of_eq zero_lt_one he.symm)))
  refine ⟨hx, ?_⟩
  have zero := (w.regularEvaluation_eq_zero hwrat
    (⟨x, hx⟩ - algebraMap K w.toValuationSubring c)).mpr
      (w.toValuationSubring.coe_mem_nonunits_iff.mp vanish)
  rw [map_sub] at zero
  exact (sub_eq_zero.mp zero).trans (w.evalAt_algebraMap c)

theorem rf_norm_count [FiniteDimensional F₀ F] [Algebra.IsSeparable F₀ F]
    (y : F) (Q : Place K F) (hQ : Q.IsRational)
    (hyne : y - algebraMap K F (Q.evalAt y) ≠ 0)
    (hfib : ∀ w ∈ (Q.restrict F₀).fiberOver F, w ≠ Q → w.ord (y - algebraMap K F (Q.evalAt y)) = 0)
      :
    ((Module.finrank F₀ F / (minpoly F₀ y).natDegree : ℕ) : ℤ)
        * (Q.restrict F₀).ord ((minpoly F₀ y).eval (algebraMap K F₀ (Q.evalAt y)))
      = Q.ord (y - algebraMap K F (Q.evalAt y)) := by
  let d := y - algebraMap K F (Q.evalAt y)
  have inert : Q.inertiaDeg F₀ = 1 :=
    ((Q.isRational_iff_restrict_and_inertiaDeg_one (F := F₀)).mp hQ).2
  have support : (Q.restrict F₀).ord (Algebra.norm F₀ (-d)) = Q.ord d := by
    rw [ord_norm_eq_sum_fiberOver_of_isSeparable (Q.restrict F₀) (neg_ne_zero.mpr hyne)]
    rw [Finset.sum_eq_single_of_mem Q (restrict_mem_fiberOver (F := F₀) Q)]
    · rw [inert, Nat.cast_one, one_mul, Q.ord_neg]
    · intro w hw ne
      rw [w.ord_neg, show w.ord d = 0 from hfib w hw ne, mul_zero]
  have norm := Algebra.norm_algebraMap_sub_eq_eval_minpoly_pow y
    (algebraMap K F₀ (Q.evalAt y))
  rw [← IsScalarTower.algebraMap_apply, ← neg_sub] at norm
  rw [← ord_zpow, zpow_natCast, ← norm]
  exact support

theorem rf_ord_specialisation [FiniteDimensional F₀ F]
    (zz : F₀) (y : F) (G : Polynomial (Polynomial K))
    (ℓ : F₀) (hℓ : algebraMap F₀ F ℓ = ((G.leadingCoeff).map (algebraMap K F)).eval (algebraMap F₀
      F zz))
    (hS4 : ∀ c : F₀,
      ((G.map (Polynomial.mapRingHom (algebraMap K F₀))).map (evalRingHom zz)).eval c
        = ℓ * (minpoly F₀ y).eval c)
    (Q : Place K F) (hQ : Q.IsRational) (hzQ : algebraMap F₀ F zz ∈ Q.toValuationSubring)
    (heQ : Q.ramificationIndex F₀ = 1)
    (hlead : G.leadingCoeff.eval (Q.evalAt (algebraMap F₀ F zz)) ≠ 0) :
    Q.ord ((G.map (Polynomial.mapRingHom (algebraMap K F))).evalEval (algebraMap F₀ F zz)
        (algebraMap K F (Q.evalAt y)))
      = (Q.restrict F₀).ord ((minpoly F₀ y).eval (algebraMap K F₀ (Q.evalAt y))) := by
  let c := algebraMap K F₀ (Q.evalAt y)
  let u := algebraMap F₀ F ℓ
  let r := (minpoly F₀ y).eval c
  have special := congrArg (algebraMap F₀ F) (hS4 c)
  rw [map_evalRingHom_eval, ← map_mapRingHom_evalEval (algebraMap F₀ F),
    Polynomial.map_map, mapRingHom_comp, ← IsScalarTower.algebraMap_eq, map_mul] at special
  have constant : algebraMap F₀ F c = algebraMap K F (Q.evalAt y) :=
    (IsScalarTower.algebraMap_apply K F₀ F _).symm
  rw [constant] at special
  have nz : Q.evalAt u ≠ 0 := by
    unfold u
    rw [hℓ, Q.evalAt_eval hQ _ hzQ]
    exact hlead
  have nonzero : u ≠ 0 := by
    intro zero
    apply nz
    rw [zero]
    exact map_zero (Q.regularEvaluation hQ)
  have cancel (a : F) : Q.ord (u * a) = Q.ord a := by
    rcases eq_or_ne a 0 with rfl | ha
    · rw [mul_zero]
    · rw [Q.ord_mul nonzero ha, Q.ord_eq_zero_of_evalAt_ne_zero hQ nz, zero_add]
  rw [special]
  change Q.ord (u * algebraMap F₀ F r) = (Q.restrict F₀).ord r
  rw [cancel, Q.ord_restrict, heQ, Nat.cast_one, one_mul]

theorem rf_tower [FiniteDimensional F₀ F] [Algebra.IsSeparable F₀ F]
    (hrat : ∀ w : Place K F, w.IsRational)
    (zz : F₀) (hzz : Transcendental K zz) (y : F)
    (G : Polynomial (Polynomial K)) (hGirr : Irreducible G)
    (hG : (G.map (Polynomial.mapRingHom (algebraMap K F))).evalEval (algebraMap F₀ F zz) y = 0)
    (ℓ : F₀) (hℓ : algebraMap F₀ F ℓ = ((G.leadingCoeff).map (algebraMap K F)).eval (algebraMap F₀
      F zz))
    (hS4 : ∀ c : F₀,
      ((G.map (Polynomial.mapRingHom (algebraMap K F₀))).map (evalRingHom zz)).eval c
        = ℓ * (minpoly F₀ y).eval c)
    (Q : Place K F) (hzQ : algebraMap F₀ F zz ∈ Q.toValuationSubring) (hyQ : y ∈
      Q.toValuationSubring)
    (he : Q.ord (algebraMap F₀ F zz - algebraMap K F (Q.evalAt (algebraMap F₀ F zz))) = 1)
    (hlead : G.leadingCoeff.eval (Q.evalAt (algebraMap F₀ F zz)) ≠ 0)
    (hsep : ∀ Q' : Place K F, Q' ≠ Q → algebraMap F₀ F zz ∈ Q'.toValuationSubring →
      Q'.evalAt (algebraMap F₀ F zz) = Q.evalAt (algebraMap F₀ F zz) →
      y ∈ Q'.toValuationSubring → Q'.evalAt y ≠ Q.evalAt y) :
    (Polynomial.derivative G).evalEval (Q.evalAt (algebraMap F₀ F zz)) (Q.evalAt y) ≠ 0 := by
  rcases eq_or_ne y (algebraMap K F (Q.evalAt y)) with constant | variableY
  · exact rf_degenerate zz hzz y G hGirr hG Q constant
  let c := Q.evalAt (algebraMap F₀ F zz)
  have unramified : Q.ramificationIndex F₀ = 1 := by
    apply Q.ramificationIndex_eq_one_of_ord_algebraMap_eq_one
      (t := zz - algebraMap K F₀ c)
    rw [map_sub, ← IsScalarTower.algebraMap_apply]
    exact he
  have positive : 1 ≤ Module.finrank F₀ F / (minpoly F₀ y).natDegree :=
    Nat.div_pos (minpoly.natDegree_le y)
      (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral y))
  apply rf_local Q (hrat Q) hzQ hyQ G hG (sub_ne_zero.mpr variableY) _ positive
  rw [rf_ord_specialisation zz y G ℓ hℓ hS4 Q (hrat Q) hzQ unramified hlead]
  apply rf_norm_count y Q (hrat Q) (sub_ne_zero.mpr variableY)
  intro w above distinct
  obtain ⟨regular, equal⟩ := rf_fibre_value zz Q hzQ he (hrat w) above
  have hy := w.mem_toValuationSubring_of_evalEval_eq_zero_of_eval_leadingCoeff_ne_zero
    (hrat w) regular G hG (by rw [equal]; exact hlead)
  apply w.ord_eq_zero_of_evalAt_ne_zero (hrat w)
  rw [w.evalAt_sub_of_mem (hrat w) hy (w.algebraMap_mem' _), w.evalAt_algebraMap]
  exact sub_ne_zero.mpr (hsep w distinct regular equal hy)

end tower

theorem rf_gauss_minpoly {K F : Type*} [Field K] [Field F] [Algebra K F]
    {z : F} (hz : Transcendental K z) (y : F)
    [FiniteDimensional (IntermediateField.adjoin K ({z} : Set F)) F]
    (G : Polynomial (Polynomial K)) (hGirr : Irreducible G)
    (hG : (G.map (Polynomial.mapRingHom (algebraMap K F))).evalEval z y = 0)
    (c : IntermediateField.adjoin K ({z} : Set F)) :
    ((G.map (Polynomial.mapRingHom (algebraMap K (IntermediateField.adjoin K ({z} : Set F))))).map
        (evalRingHom (⟨z, IntermediateField.mem_adjoin_simple_self K z⟩ :
          IntermediateField.adjoin K ({z} : Set F)))).eval c
      = ((G.leadingCoeff).map (algebraMap K (IntermediateField.adjoin K ({z} : Set F)))).eval
            ⟨z, IntermediateField.mem_adjoin_simple_self K z⟩
        * (minpoly (IntermediateField.adjoin K ({z} : Set F)) y).eval c := by
  rw [map_evalRingHom_eq_C_mul_minpoly_of_transcendental hz y G hGirr hG, eval_mul, eval_C]

end AlgebraicCurve.Place
end AlgebraicCurves.Places.Proofs.SeparableDerivativeNonvanishing

namespace AlgebraicCurve.Place

open AlgebraicCurves.Places.Proofs.SeparableDerivativeNonvanishing.AlgebraicCurve.Place

theorem derivative_evalEval_evalAt_ne_zero_of_ord_sub_eq_one_of_forall_evalAt_ne_of_isSeparable
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (x₀ : F) [FiniteDimensional (IntermediateField.adjoin K ({x₀} : Set F)) F]
    (hrat : ∀ w : Place K F, w.IsRational)
    {z y : F} (hz : Transcendental K z)
    [Algebra.IsSeparable (IntermediateField.adjoin K ({z} : Set F)) F]
    (G : Polynomial (Polynomial K)) (hGirr : Irreducible G)
    (hG : (G.map (Polynomial.mapRingHom (algebraMap K F))).evalEval z y = 0)
    (Q : Place K F) (hzQ : z ∈ Q.toValuationSubring) (hyQ : y ∈ Q.toValuationSubring)
    (he : Q.ord (z - algebraMap K F (Q.evalAt z)) = 1)
    (hlead : G.leadingCoeff.eval (Q.evalAt z) ≠ 0)
    (hsep : ∀ Q' : Place K F, Q' ≠ Q → z ∈ Q'.toValuationSubring → Q'.evalAt z = Q.evalAt z →
      y ∈ Q'.toValuationSubring → Q'.evalAt y ≠ Q.evalAt y) :
    (Polynomial.derivative G).evalEval (Q.evalAt z) (Q.evalAt y) ≠ 0 := by
  let L := IntermediateField.adjoin K ({z} : Set F)
  let a : L := ⟨z, IntermediateField.mem_adjoin_simple_self K z⟩
  have finite : FiniteDimensional L F := finiteDimensional_adjoin_of_transcendental x₀ hz
  have tr : Transcendental K a :=
    (transcendental_algebraMap_iff (algebraMap L F).injective).mp hz
  refine rf_tower hrat a tr y G hGirr hG ((G.leadingCoeff.map (algebraMap K L)).eval a)
    ?_ (rf_gauss_minpoly hz y G hGirr hG) Q hzQ hyQ he hlead hsep
  rewrite [eval_map, hom_eval₂, ← IsScalarTower.algebraMap_eq, ← eval_map]
  rfl

theorem derivative_evalEval_evalAt_ne_zero_of_ord_sub_eq_one_of_forall_evalAt_ne
    {K F : Type*} [Field K] [CharZero K] [Field F] [Algebra K F]
    (x₀ : F) [FiniteDimensional (IntermediateField.adjoin K ({x₀} : Set F)) F]
    (hrat : ∀ w : Place K F, w.IsRational)
    {z y : F} (hz : Transcendental K z)
    (G : Polynomial (Polynomial K)) (hGirr : Irreducible G)
    (hG : (G.map (Polynomial.mapRingHom (algebraMap K F))).evalEval z y = 0)
    (Q : Place K F) (hzQ : z ∈ Q.toValuationSubring) (hyQ : y ∈ Q.toValuationSubring)
    (he : Q.ord (z - algebraMap K F (Q.evalAt z)) = 1)
    (hlead : G.leadingCoeff.eval (Q.evalAt z) ≠ 0)
    (hsep : ∀ Q' : Place K F, Q' ≠ Q → z ∈ Q'.toValuationSubring → Q'.evalAt z = Q.evalAt z →
      y ∈ Q'.toValuationSubring → Q'.evalAt y ≠ Q.evalAt y) :
    (Polynomial.derivative G).evalEval (Q.evalAt z) (Q.evalAt y) ≠ 0 := by
  let L := IntermediateField.adjoin K ({z} : Set F)
  have finite : FiniteDimensional L F := finiteDimensional_adjoin_of_transcendental x₀ hz
  have char : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have sep : Algebra.IsSeparable L F := Algebra.IsSeparable.of_integral L F
  exact derivative_evalEval_evalAt_ne_zero_of_ord_sub_eq_one_of_forall_evalAt_ne_of_isSeparable
    x₀ hrat hz G hGirr hG Q hzQ hyQ he hlead hsep

end AlgebraicCurve.Place

open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
open _root_.AlgebraicCurve in
attribute [-instance]
  instFundamentalIdentityOfSumRamificationInertia
open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsScalarTowerResidueFieldRestrictPushforward
  instAlgebraResidueFieldRestrictPushforward
  instIsLocalHomRestrictInclusion
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
  AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single
  AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber
  AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward
  AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom
  AlgebraicCurve.Pic0.coe_pullbackDegZeroHom
