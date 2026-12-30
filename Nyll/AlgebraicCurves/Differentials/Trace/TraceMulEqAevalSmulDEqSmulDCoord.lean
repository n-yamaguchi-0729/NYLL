/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.DedekindDomain.Different

public import Nyll.AlgebraicCurves.Differentials.Regular.Regular
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
public import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
public import Nyll.AlgebraicCurves.Places.Differentials.OrdDiffCoeffDNonnegPerfectField
public import Nyll.AlgebraicCurves.Differentials.Kaehler.KaehlerRankOneTranscendental
public import Nyll.AlgebraicCurves.Places.Orders.MemRangeAlgebraMapOrdEqZeroAlgClosed

import Mathlib.FieldTheory.RatFunc.IntermediateField
import Nyll.AlgebraicCurves.Differentials.Residues.RationalSimplePoles
import Nyll.AlgebraicCurves.Places.Rational.RatFuncEllSubEllEqGenusZero
import Nyll.AlgebraicCurves.Places.Differentials.IsRegularAtHasSimplePoleAtHasSimpleResidueSumTraceAlong

/-! # Polynomial traces of regular differentials

The trace of a differential regular above the affine line is regular on that
line. Since dX generates at every finite prime, the coefficient of this trace
has no finite poles. The inseparable case follows from the zero field trace.
-/

public section

open AlgebraicCurve AlgebraicCurve.RationalFunctionField Polynomial KaehlerDifferential
open scoped IntermediateField

namespace AlgebraicCurves.Differentials.Proofs
namespace Exists_trace_mul_eq_aeval_of_forall_exists_smul_D_eq_smul_dCoord
namespace AlgebraicCurve.DedekindTraceProof

/-- Chain rule with varying coefficients, used for the orbit polynomial at a wild place. -/
theorem derivation_eval {K F : Type*} [Field K] [Field F] [Algebra K F]
    (δ : Derivation K F F) (p : F[X]) (θ : F) :
    δ (p.eval θ) = (derivative p).eval θ * δ θ + p.sum (fun i a => δ a * θ ^ i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval_add, map_add, hp, hq, derivative_add, eval_add, add_mul,
      Polynomial.sum_add_index p q (fun i a => δ a * θ ^ i) (fun _ => by simp only [map_zero,
        zero_mul])
        (fun _ _ _ => by simp only [map_add, add_mul])]
    exact add_add_add_comm _ _ _ _
  | monomial n a =>
    rw [derivative_monomial, eval_monomial, eval_monomial,
      Polynomial.sum_monomial_index (n := n) a (fun i a => δ a * θ ^ i) (by simp only [map_zero,
        zero_mul]),
      Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul,
      nsmul_eq_mul, smul_eq_mul]
    ring

end AlgebraicCurve.DedekindTraceProof
end Exists_trace_mul_eq_aeval_of_forall_exists_smul_D_eq_smul_dCoord
end AlgebraicCurves.Differentials.Proofs

namespace AlgebraicCurve

open AlgebraicCurves.Differentials.Residues.Proofs.RationalSimplePoles.AlgebraicCurve
  (dX dX_ne_zero p1DifferentialCoeffUnitFinite_dX_of_perfectField)
open AlgebraicCurve.Place
  renaming
isRegularAt_and_hasSimplePoleAt_and_hasSimpleResidue_sum_traceAlong_of_separableAlong_of_isAlgClosed
    → traceRegular
open AlgebraicCurves.Places.Rational.Proofs
open RationalFunctionField_ell_sub_ell_eq_genus_zero.RRSol.RationalFunctionField
  (exists_eq_algebraMap_of_forall_ord_nonneg)

private theorem polynomial_of_regular_dX {K : Type*} [Field K] [IsAlgClosed K]
    [DecidableEq (RatFunc K)] (y : RatFunc K)
    (regular : ∀ v : Place K (RatFunc K), v ≠ placeInfty K → v.IsRegularAt (y • dX K)) :
    ∃ p : K[X], algebraMap K[X] (RatFunc K) p = y := by
  by_cases nz : y = 0
  · exact ⟨0, (map_zero _).trans nz.symm⟩
  have : IsCurveOver K (RatFunc K) := instIsCurveOverRatFunc K
  have finite : FiniteDimensional K⟮(RatFunc.X : RatFunc K)⟯ (RatFunc K) := by
    rw [RatFunc.adjoin_X]
    exact FiniteDimensional.of_finrank_pos
      (by rw [IntermediateField.finrank_top]; exact Nat.one_pos)
  have : Algebra.EssFiniteType K (RatFunc K) :=
    essFiniteType_of_transcendental_of_finiteDimensional RatFunc.transcendental_X finite
  have : ∀ v : Place K (RatFunc K), v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  apply exists_eq_algebraMap_of_forall_ord_nonneg K nz
  intro w
  let v : Place K (RatFunc K) := Place.ofHeightOneSpectrum w
  have hv : v ≠ placeInfty K := (placeInfty_ne_ofHeightOneSpectrum K w).symm
  obtain ⟨g, mem, eq⟩ := regular v hv
  have bound := v.ord_nonneg_of_mem mem
  rw [← v.differentialCoeff_unique eq, v.differentialCoeff_smul,
    v.ord_mul nz (v.differentialCoeff_ne_zero (dX_ne_zero K)),
    p1DifferentialCoeffUnitFinite_dX_of_perfectField K v hv, add_zero] at bound
  exact bound

theorem exists_trace_mul_eq_aeval_of_forall_exists_smul_D_eq_smul_dCoord
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [AlgebraicCurve.IsCurveOver K F]
    (t : F) (ht : Transcendental K t)
    [FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F]
    (x : F)
    (hx : ∀ w : AlgebraicCurve.Place K F, 0 ≤ w.ord t →
      ∃ g ∈ w.toValuationSubring, x • KaehlerDifferential.D K F t = g • w.dCoord)
    (b : F) (hb : IsIntegral (Algebra.adjoin K ({t} : Set F)) b) :
    ∃ P : Polynomial K,
      ((Algebra.trace (IntermediateField.adjoin K ({t} : Set F)) F (x * b) :
          IntermediateField.adjoin K ({t} : Set F)) : F) = Polynomial.aeval t P := by
  classical
  by_cases sep : Algebra.IsSeparable K⟮t⟯ F
  case neg =>
    refine ⟨0, ?_⟩
    rw [Algebra.trace_eq_zero_of_not_isSeparable sep, LinearMap.zero_apply, map_zero]
    rfl
  let e := RatFunc.algEquivOfTranscendental t ht
  let φ := (K⟮t⟯).val.comp e.toAlgHom
  let : Algebra (RatFunc K) F := φ.toRingHom.toAlgebra
  have Xeq : φ RatFunc.X = t := RatFunc.algEquivOfTranscendental_X t ht
  have square : (algebraMap (RatFunc K) F).comp e.symm.toRingEquiv.toRingHom =
      (RingEquiv.refl F).toRingHom.comp (algebraMap K⟮t⟯ F) := by
    apply RingHom.ext
    intro y
    change (e (e.symm y) : F) = (y : F)
    rw [e.apply_symm_apply]
  have : FiniteDimensional (RatFunc K) F :=
    Module.Finite.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl F) square
  have integral : φ.toRingHom.IsIntegral := fun y => IsIntegral.of_finite (RatFunc K) y
  have separable : SeparableAlong K φ :=
    Algebra.IsSeparable.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl F) square
  have : HasPrincipalDivisors K F := IsCurveOver.hasPrincipalDivisors
  have finite : FiniteDimensional K⟮(RatFunc.X : RatFunc K)⟯ (RatFunc K) := by
    rw [RatFunc.adjoin_X]
    exact FiniteDimensional.of_finrank_pos
      (by rw [IntermediateField.finrank_top]; exact Nat.one_pos)
  let y := Algebra.trace (RatFunc K) F (x * b)
  have regular (v : Place K (RatFunc K)) (hv : v ≠ placeInfty K) :
      v.IsRegularAt (y • dX K) := by
    change v.IsRegularAt ((let _ := algebraAlong φ; Algebra.trace (RatFunc K) F (x * b)) • dX K)
    rw [← Differential.traceAlong_smul_pullbackAlong φ separable]
    apply (traceRegular
      RatFunc.transcendental_X finite ht inferInstance φ integral separable v _).1
    intro w hw
    have wt : t ∈ w.toValuationSubring := by
      rw [← Xeq]
      change RatFunc.X ∈ (w.restrictAlong φ integral).toValuationSubring
      rw [Place.mem_fiberAlong.mp hw]
      exact v.integral_iff_order.mpr (ord_X_nonneg_of_ne_placeInfty K hv)
    obtain ⟨g, hg, eq⟩ := hx w (w.ord_nonneg_of_mem wt)
    refine ⟨b * g, mul_mem (w.mem_toValuationSubring_of_isIntegral_adjoin wt hb) hg, ?_⟩
    rw [dX, Differential.pullbackAlong_D, Xeq, mul_comm x b, mul_smul, eq, mul_smul]
  obtain ⟨p, hp⟩ := polynomial_of_regular_dX y regular
  refine ⟨p, ?_⟩
  have traceEq : e y = Algebra.trace K⟮t⟯ F (x * b) :=
    Algebra.trace_eq_of_ringEquiv (C := F) e.toRingEquiv rfl (x * b)
  rw [← traceEq]
  change φ y = _
  rw [← hp, ← RatFunc.aeval_X_left_eq_algebraMap, ← Xeq, aeval_algHom_apply]

end AlgebraicCurve
