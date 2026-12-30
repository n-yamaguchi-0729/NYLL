/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Regular.Regular
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Differentials.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Differentials.Kaehler.KaehlerRankOneTranscendental
public import Nyll.AlgebraicCurves.Places.Taylor.DerivationCoefficients
public import Nyll.AlgebraicCurves.Places.Differentials.OrdDiffCoeffDNonnegPerfectField
public import Nyll.AlgebraicCurves.Places.NormTrace.OrdNormSubEqOrdEval
public import Nyll.AlgebraicCurves.Divisors.Norm.PushforwardNormFormulaSeparable
public import Nyll.AlgebraicCurves.Places.Ramification.InertiaDegEqOneIsRational
public import Nyll.AlgebraicCurves.Places.Orders.IsIntegralAdjoinEqTopOrdSubAlgebraMapEqOne
public import Mathlib.RingTheory.DedekindDomain.Different

import Nyll.AlgebraicCurves.Differentials.Kaehler.TranscendentalSeparable
import Nyll.AlgebraicCurves.Differentials.Logarithmic.LocalUnitDerivativeRegular
import Nyll.AlgebraicCurves.Places.Orders.IsIntegralAdjoinOrdEqOneOrdEqZero
import Nyll.AlgebraicCurves.Places.Rational.RatFuncPrincipalDegreeEqZero
import Nyll.AlgebraicCurves.Places.Differentials.IsRegularAtHasSimplePoleAtHasSimpleResidueSumTraceAlong

/-! # Detecting poles by pairing with integral functions

For a pole in a finite fibre, choose a multiplier giving a simple pole there
and no poles elsewhere in the fibre. The resulting residue sum is nonzero.
If all traces are polynomial, residue adjunction makes this impossible.
-/

public section

namespace AlgebraicCurve

open KaehlerDifferential IntermediateField
open AlgebraicCurves.Places.Proofs.SimpleResidueTraceSum.AlgebraicCurve.ResTraceAlgClosedProof
  (trace_residueField_eq_zero_iff residue_ne_zero_of_not_mem)
open AlgebraicCurves.Places.Rational.Proofs
open RationalFunctionField_isPrincipal_of_degree_eq_zero.AlgebraicCurve.RationalFunctionField.W2B
  (ord_prod)

section

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  (t : F) [FiniteDimensional K⟮t⟯ F] [Algebra.IsSeparable K⟮t⟯ F]

private theorem integral_with_orders (ht : Transcendental K t)
    (S : Finset (Place K F)) (finite : ∀ v ∈ S, t ∈ v.toValuationSubring)
    (n : Place K F → ℕ) :
    ∃ b : F, IsIntegral (Algebra.adjoin K {t}) b ∧ b ≠ 0 ∧
      ∀ v ∈ S, v.ord b = n v := by
  classical
  choose y integral here away using fun i : ↥S =>
    Place.exists_isIntegral_adjoin_and_ord_eq_one_and_forall_ord_eq_zero t ht S i.val i.property
      finite
  let f (i : ↥S) := y i ^ n i.val
  have nz (i : ↥S) (_ : i ∈ S.attach) : f i ≠ 0 := by
    apply pow_ne_zero
    intro h
    have bad := here i
    rw [h, Place.ord_zero] at bad
    exact zero_ne_one bad
  refine ⟨∏ i ∈ S.attach, f i, ?_, Finset.prod_ne_zero_iff.mpr nz, ?_⟩
  · change (∏ i ∈ S.attach, f i) ∈ integralClosure (Algebra.adjoin K {t}) F
    exact prod_mem fun i _ => pow_mem (show y i ∈ integralClosure (Algebra.adjoin K {t}) F
      from integral i) _
  intro v hv
  let j : ↥S := ⟨v, hv⟩
  rw [ord_prod v S.attach f nz, Finset.sum_eq_single_of_mem j (Finset.mem_attach S j)]
  · change j.val.ord (y j ^ n j.val) = (n j.val : ℤ)
    rw [← zpow_natCast, Place.ord_zpow, here, mul_one]
  · intro i _ ne
    have distinct : v ≠ i.val := fun h => ne (Subtype.ext h.symm)
    unfold f
    rw [← zpow_natCast, Place.ord_zpow, away i v hv distinct, mul_zero]

variable [IsAlgClosed K] [IsCurveOver K F]

private theorem integral_of_residue_tests (ht : Transcendental K t)
    (S : Finset (Place K F)) (finite : ∀ v ∈ S, t ∈ v.toValuationSubring)
    (c : Place K F → F)
    (tests : ∀ b : F, IsIntegral (Algebra.adjoin K {t}) b →
      (∑ v ∈ S, Algebra.trace K v.ResidueField (v.localResidue (b * c v))) = 0)
    (w : Place K F) (hw : w ∈ S) : c w ∈ w.toValuationSubring := by
  classical
  by_contra pole
  have cn : c w ≠ 0 := fun eq => pole (eq.symm ▸ zero_mem _)
  have neg := lt_of_not_ge (mt w.integral_iff_order.mpr pole)
  let n (v : Place K F) := (-v.ord (c v) - if v = w then 1 else 0).toNat
  obtain ⟨b, hb, bn, order⟩ := integral_with_orders t ht S finite n
  have none (v : Place K F) (hv : v ∈ S) (ne : v ≠ w) :
      Algebra.trace K v.ResidueField (v.localResidue (b * c v)) = 0 := by
    have mem : b * c v ∈ v.toValuationSubring := by
      by_cases h : c v = 0
      · rw [h, mul_zero]
        exact zero_mem _
      rw [v.integral_iff_order, v.ord_mul bn h, order v hv]
      simp only [n, ite_eq_right ne]
      omega
    rw [v.localResidue_of_mem mem, map_zero]
  have total := tests b hb
  rw [Finset.sum_eq_single_of_mem w hw none, trace_residueField_eq_zero_iff] at total
  have simple : w.ord (b * c w) = -1 := by
    rw [w.ord_mul bn cn, order w hw]
    unfold n
    rw [ite_eq_left rfl]
    omega
  have mem : w.uniformizer * (b * c w) ∈ w.toValuationSubring := by
    rw [w.integral_iff_order, w.ord_mul w.uniformizer_ne_zero (mul_ne_zero bn cn),
      w.ord_uniformizer, simple]
    omega
  rw [w.localResidue_simplePole _ mem] at total
  refine residue_ne_zero_of_not_mem w ?_ mem total
  rw [w.integral_iff_order, simple]
  omega

end

theorem exists_smul_D_eq_smul_dCoord_of_forall_isIntegral_trace_mul_eq_aeval
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [AlgebraicCurve.IsCurveOver K F]
    (t : F) (ht : Transcendental K t)
    [FiniteDimensional (IntermediateField.adjoin K ({t} : Set F)) F]
    (x : F)
    (hx : ∀ b : F, IsIntegral (Algebra.adjoin K ({t} : Set F)) b →
      ∃ P : Polynomial K,
        ((Algebra.trace (IntermediateField.adjoin K ({t} : Set F)) F (x * b) :
            IntermediateField.adjoin K ({t} : Set F)) : F) = Polynomial.aeval t P)
    (w : AlgebraicCurve.Place K F) (hw : 0 ≤ w.ord t) :
    ∃ g ∈ w.toValuationSubring, x • KaehlerDifferential.D K F t = g • w.dCoord := by
  classical
  by_cases zero : D K F t = 0
  · refine ⟨0, zero_mem _, ?_⟩
    rw [zero, smul_zero, zero_smul]
  have : Algebra.FormallyUnramified K⟮t⟯ F :=
    unramified_over_coordinate t
      ((finrank_eq_one_iff_of_ne_zero' _ zero).mp IsCurveOver.finrank_kaehler)
  have : Algebra.IsSeparable K⟮t⟯ F := Algebra.FormallyUnramified.isSeparable _ _
  let E := K⟮t⟯
  let u : E := AdjoinSimple.gen K t
  have tr : Transcendental K u := fun h => ht (h.algHom E.val)
  have finite : FiniteDimensional K⟮u⟯ E := by
    have top : K⟮u⟯ = ⊤ := by
      apply IntermediateField.lift_injective
      rw [lift_adjoin_simple, lift_top]
      rfl
    rw [top]
    exact FiniteDimensional.of_finrank_pos
      (by rw [IntermediateField.finrank_top]; exact Nat.one_pos)
  have : IsCurveOver K E := isCurveOver_of_transcendental_of_perfectField tr finite
  have : HasPrincipalDivisors K E := IsCurveOver.hasPrincipalDivisors
  have : HasPrincipalDivisors K F := IsCurveOver.hasPrincipalDivisors
  have : Algebra.EssFiniteType K E := essFiniteType_of_transcendental_of_finiteDimensional tr finite
  have : Algebra.EssFiniteType K F :=
    essFiniteType_of_transcendental_of_finiteDimensional ht inferInstance
  have : ∀ v : Place K E, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  let v := w.restrict E
  have hu : u ∈ v.toValuationSubring := w.integral_iff_order.mpr hw
  have above (q : Place K F) (hq : q ∈ v.fiber F) : t ∈ q.toValuationSubring := by
    change u ∈ (q.restrict E).toValuationSubring
    rwa [Place.mem_fiber.mp hq]
  let c (q : Place K F) := q.differentialCoeff (x • D K F t)
  refine ⟨c w, ?_, (w.differentialCoeff_smul_dCoord _).symm⟩
  refine integral_of_residue_tests t ht (v.fiber F) above c ?_ w (Place.mem_fiber.mpr rfl)
  intro b hb
  obtain ⟨p, hp⟩ := hx b hb
  have mem : Algebra.trace E F (x * b) ∈ v.toValuationSubring := by
    change ((Algebra.trace E F (x * b) : E) : F) ∈ w.toValuationSubring
    rw [hp]
    apply w.mem_toValuationSubring_of_isIntegral_adjoin (w.integral_iff_order.mpr hw)
    have h : Polynomial.aeval t p ∈ Algebra.adjoin K {t} := by
      rw [Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨p, rfl⟩
    exact isIntegral_algebraMap (x := (⟨_, h⟩ : Algebra.adjoin K {t}))
  have adj := residueAdjunction_of_completion_trace
    (residueTraceCompletionCommute (K := K) (E := E) (F := F))
    (completionTraceSum_of_isSeparable (K := K) (E := E) (F := F))
  have pull : kaehlerPullback K F E (D K E u) = D K F t := by
    change KaehlerDifferential.map K K E F (D K E u) = _
    rw [KaehlerDifferential.map_D]
    rfl
  have sum := adj v (D K E u) (x * b)
  rw [pull] at sum
  refine Eq.trans ?_ (sum.trans ?_)
  · refine Finset.sum_congr rfl fun q _ => ?_
    exact kaehlerResidueTerm_smul_diagonal x (D K F t) b q
  · exact kaehlerResidueTerm_eq_zero_of_ord_nonneg
      (Or.inr (v.ord_nonneg_of_mem (mul_mem mem (v.differentialCoeff_D_mem_of_mem hu))))

end AlgebraicCurve
