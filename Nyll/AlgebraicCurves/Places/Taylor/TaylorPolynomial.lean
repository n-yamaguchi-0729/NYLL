/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.PowerSeries.Basic
public import Nyll.AlgebraicCurves.Places.Taylor.Taylor
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PowerSeries.Inverse
import Nyll.AlgebraicCurves.Places.Evaluation.BivariateEvaluation

/-!
# Evaluating polynomials on Taylor series

The expansion is an algebra map from the local ring. Polynomial substitution
commutes with it by functoriality. After extending constants, the simple-root
criterion identifies the resulting series from the equation and initial value.
-/

@[expose] public section

noncomputable section

open AlgebraicCurve AlgebraicCurve.Place Polynomial

namespace AlgebraicCurves.Places.Proofs.Place_mk_taylorCoeff_aeval.JetBridge

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem mk_taylorCoeff_algebraMap (v : Place K F) (t : F) (c : K) :
    (PowerSeries.mk fun n => taylorCoeff v t n (algebraMap K F c)) = PowerSeries.C c := by
  exact PowerSeries.ext fun n => (PowerSeries.coeff_mk n _).trans
    ((v.taylorCoeff_algebraMap t c n).trans (PowerSeries.coeff_C n c).symm)

/-- Algebra homomorphism on the regular functions at the chosen point. -/
def _root_.AlgebraicCurve.Place.expansionHom (v : Place K F) (hv : v.IsRational)
    {t : F} (ht : v.ord t = 1) : v.toValuationSubring →ₐ[K] PowerSeries K where
  toFun x := v.taylorSeries t x
  map_zero' := by
    change (PowerSeries.mk fun n => v.taylorCoeff t n 0) = 0
    simpa only [map_zero] using mk_taylorCoeff_algebraMap v t 0
  map_one' := by
    change (PowerSeries.mk fun n => v.taylorCoeff t n 1) = 1
    simpa only [map_one] using mk_taylorCoeff_algebraMap v t 1
  map_mul' x y := v.taylorSeries_mul hv ht x.property y.property
  map_add' x y := by
    ext n
    rw [map_add, coeff_taylorSeries, coeff_taylorSeries, coeff_taylorSeries]
    exact v.taylorCoeff_add hv ht x.property y.property n
  commutes' a := by
    rw [← PowerSeries.C_eq_algebraMap]
    exact mk_taylorCoeff_algebraMap v t a

theorem mk_taylorCoeff_add (v : Place K F) (hv : v.IsRational) {t : F} (ht : v.ord t = 1)
    {f g : F} (hf : f ∈ v.toValuationSubring) (hg : g ∈ v.toValuationSubring) :
    (PowerSeries.mk fun n => taylorCoeff v t n (f + g))
      = (PowerSeries.mk fun n => taylorCoeff v t n f) + (PowerSeries.mk fun n => taylorCoeff v t n
        g) := by
  exact map_add (v.expansionHom hv ht) ⟨f, hf⟩ ⟨g, hg⟩

theorem mk_taylorCoeff_mul (v : Place K F) (hv : v.IsRational) {t : F} (ht : v.ord t = 1)
    {f g : F} (hf : f ∈ v.toValuationSubring) (hg : g ∈ v.toValuationSubring) :
    (PowerSeries.mk fun n => taylorCoeff v t n (f * g))
      = (PowerSeries.mk fun n => taylorCoeff v t n f) * (PowerSeries.mk fun n => taylorCoeff v t n
        g) := by
  exact map_mul (v.expansionHom hv ht) ⟨f, hf⟩ ⟨g, hg⟩

private theorem lift_aeval (v : Place K F) {σ : Type*} (f : σ → F)
    (hf : ∀ s, f s ∈ v.toValuationSubring) (H : MvPolynomial σ K) :
    ((MvPolynomial.aeval (fun i => (⟨f i, hf i⟩ : v.toValuationSubring)) H :
      v.toValuationSubring) : F) = MvPolynomial.aeval f H := by
  let φ := IsScalarTower.toAlgHom K v.toValuationSubring F
  let g : σ → v.toValuationSubring := fun i => ⟨f i, hf i⟩
  have eq : (fun i => φ (g i)) = f := rfl
  exact (MvPolynomial.comp_aeval_apply g φ H).trans
    (congrArg (fun h : σ → F => MvPolynomial.aeval h H) eq)

theorem aeval_mem_toValuationSubring (v : Place K F) {σ : Type*} (f : σ → F)
    (hf : ∀ s, f s ∈ v.toValuationSubring) (H : MvPolynomial σ K) :
    MvPolynomial.aeval f H ∈ v.toValuationSubring := by
  rw [← lift_aeval v f hf H]
  exact SetLike.coe_mem _

theorem mk_taylorCoeff_aeval (v : Place K F) (hv : v.IsRational) {t : F} (ht : v.ord t = 1)
    {σ : Type*} (f : σ → F) (hf : ∀ s, f s ∈ v.toValuationSubring) (H : MvPolynomial σ K) :
    (PowerSeries.mk fun n => taylorCoeff v t n (MvPolynomial.aeval f H))
      = MvPolynomial.aeval (fun s => PowerSeries.mk fun n => taylorCoeff v t n (f s)) H := by
  rw [← lift_aeval v f hf H]
  let g : σ → v.toValuationSubring := fun i => ⟨f i, hf i⟩
  change v.expansionHom hv ht (MvPolynomial.aeval g H) = _
  exact MvPolynomial.comp_aeval_apply g (v.expansionHom hv ht) H

end AlgebraicCurves.Places.Proofs.Place_mk_taylorCoeff_aeval.JetBridge

open AlgebraicCurves.Places.Proofs.Place_mk_taylorCoeff_aeval

theorem _root_.AlgebraicCurve.Place.mk_taylorCoeff_aeval {K F : Type*} [Field K] [Field F] [Algebra
  K F]
    (v : Place K F) (hv : v.IsRational) {t : F} (ht : v.ord t = 1)
    {σ : Type*} (f : σ → F) (hf : ∀ s, f s ∈ v.toValuationSubring) (H : MvPolynomial σ K) :
    (PowerSeries.mk fun n => taylorCoeff v t n (MvPolynomial.aeval f H))
      = MvPolynomial.aeval (fun s => PowerSeries.mk fun n => taylorCoeff v t n (f s)) H :=
  JetBridge.mk_taylorCoeff_aeval v hv ht f hf H

theorem _root_.AlgebraicCurve.Place.mk_taylorCoeff_eq_C_add_X
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (_hv : v.IsRational) {z : F} (_hz : z ∈ v.toValuationSubring)
    (ht : v.ord (z - algebraMap K F (v.evalAt z)) = 1) :
    (PowerSeries.mk fun n => taylorCoeff v (z - algebraMap K F (v.evalAt z)) n z)
      = PowerSeries.C (v.evalAt z) + PowerSeries.X := by
  let t := z - algebraMap K F (v.evalAt z)
  have nz : t ≠ 0 := fun zero =>
    zero_ne_one ((v.ord_zero.symm.trans (congrArg v.ord zero.symm)).trans ht)
  have step : v.taylorRem t z 1 = 1 := mul_inv_cancel₀ nz
  have unit : v.taylorSeries t 1 = 1 := map_one (v.expansionHom _hv ht)
  refine (v.taylorSeries_shift t z).trans ?_
  rw [step, unit, mul_one]

private theorem transport_evalEval {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    (i : R →+* A) (j : A →+* B) (k : R →+* B) (comm : j.comp i = k)
    (G : Polynomial (Polynomial R)) (x y : A) :
    j ((G.map (mapRingHom i)).evalEval x y) =
      (G.map (mapRingHom k)).evalEval (j x) (j y) := by
  rw [← map_mapRingHom_evalEval, Polynomial.map_map, mapRingHom_comp, comm]

theorem _root_.AlgebraicCurve.Place.mk_taylorCoeff_evalEval
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (hv : v.IsRational) {t : F} (ht : v.ord t = 1) {z y : F}
    (hz : z ∈ v.toValuationSubring) (hy : y ∈ v.toValuationSubring)
    (G : Polynomial (Polynomial K)) :
    (PowerSeries.mk fun n =>
        taylorCoeff v t n ((G.map (Polynomial.mapRingHom (algebraMap K F))).evalEval z y))
      = (G.map (Polynomial.mapRingHom (algebraMap K (PowerSeries K)))).evalEval
          (PowerSeries.mk fun n => taylorCoeff v t n z) (PowerSeries.mk fun n => taylorCoeff v t n
            y) := by
  let a : v.toValuationSubring := ⟨z, hz⟩
  let b : v.toValuationSubring := ⟨y, hy⟩
  let e := v.expansionHom hv ht
  rw [← v.coe_evalEval G a b]
  exact transport_evalEval (algebraMap K v.toValuationSubring) e.toRingHom
    (algebraMap K (PowerSeries K)) (RingHom.ext e.commutes) G a b

theorem _root_.AlgebraicCurve.Place.evalEval_C_add_X_mk_taylorCoeff_eq_zero
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (hv : v.IsRational) {z y : F}
    (hz : z ∈ v.toValuationSubring) (hy : y ∈ v.toValuationSubring)
    (ht : v.ord (z - algebraMap K F (v.evalAt z)) = 1)
    (G : Polynomial (Polynomial K))
    (hG : (G.map (Polynomial.mapRingHom (algebraMap K F))).evalEval z y = 0) :
    (G.map (Polynomial.mapRingHom (algebraMap K (PowerSeries K)))).evalEval
        (PowerSeries.C (v.evalAt z) + PowerSeries.X)
        (PowerSeries.mk fun n => taylorCoeff v (z - algebraMap K F (v.evalAt z)) n y) = 0 := by
  rw [← v.mk_taylorCoeff_eq_C_add_X hv hz ht, ← v.mk_taylorCoeff_evalEval hv ht hz hy G, hG]
  exact map_zero (v.expansionHom hv ht)

/-- A simple branch is determined by its initial value. -/
private theorem unique_branch {L : Type*} [Field L] (P : Polynomial (Polynomial (PowerSeries L)))
    (x a b : PowerSeries L) (ha : P.evalEval x a = 0) (hb : P.evalEval x b = 0)
    (same : PowerSeries.constantCoeff a = PowerSeries.constantCoeff b)
    (simple : PowerSeries.constantCoeff (P.derivative.evalEval x a) ≠ 0) : a = b := by
  apply IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (f := P.map (evalRingHom x))
  · exact (map_evalRingHom_eval x a P).trans ha
  · exact (map_evalRingHom_eval x b P).trans hb
  · rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, same, sub_self]
    exact not_isUnit_zero
  · rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, derivative_map,
      map_evalRingHom_eval]
    exact simple

theorem _root_.AlgebraicCurve.Place.eq_map_mk_taylorCoeff_of_evalEval_C_add_X_eq_zero
    {K F : Type*} [Field K] [Field F] [Algebra K F] {L : Type*} [Field L] (ι : K →+* L)
    (v : Place K F) (hv : v.IsRational) {z y : F}
    (hz : z ∈ v.toValuationSubring) (hy : y ∈ v.toValuationSubring)
    (ht : v.ord (z - algebraMap K F (v.evalAt z)) = 1)
    (G : Polynomial (Polynomial K))
    (hG : (G.map (Polynomial.mapRingHom (algebraMap K F))).evalEval z y = 0)
    (hsep : (Polynomial.derivative G).evalEval (v.evalAt z) (v.evalAt y) ≠ 0)
    (Y : PowerSeries L) (hY0 : PowerSeries.constantCoeff Y = ι (v.evalAt y))
    (hY : (G.map (Polynomial.mapRingHom (PowerSeries.C.comp ι))).evalEval
        (PowerSeries.C (ι (v.evalAt z)) + PowerSeries.X) Y = 0) :
    Y = PowerSeries.map ι
          (PowerSeries.mk fun n => taylorCoeff v (z - algebraMap K F (v.evalAt z)) n y) := by
  let t := z - algebraMap K F (v.evalAt z)
  let fromK : K →+* PowerSeries L := PowerSeries.C.comp ι
  let x : PowerSeries L := PowerSeries.C (ι (v.evalAt z)) + PowerSeries.X
  let expand := v.taylorSeries t y
  apply unique_branch (G.map (mapRingHom fromK)) x Y (PowerSeries.map ι expand) hY
  · have constants : (PowerSeries.map ι).comp (algebraMap K (PowerSeries K)) = fromK := by
      apply RingHom.ext
      intro c
      exact PowerSeries.map_C ι c
    have zeros := congrArg (PowerSeries.map ι)
      (v.evalEval_C_add_X_mk_taylorCoeff_eq_zero hv hz hy ht G hG)
    rw [transport_evalEval _ _ _ constants, map_add, PowerSeries.map_C, PowerSeries.map_X,
      map_zero] at zeros
    exact zeros
  · rw [hY0, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
    exact congrArg ι (v.coeff_taylorSeries t y 0).symm
  · have constants : PowerSeries.constantCoeff.comp fromK = ι :=
      RingHom.ext fun c => PowerSeries.constantCoeff_C (ι c)
    have initial : PowerSeries.constantCoeff x = ι (v.evalAt z) := by
      unfold x
      rw [map_add, PowerSeries.constantCoeff_X, add_zero, PowerSeries.constantCoeff_C]
    rw [derivative_map, transport_evalEval _ _ _ constants, initial, hY0,
      map_mapRingHom_evalEval]
    exact (_root_.map_ne_zero ι).mpr hsep

end
