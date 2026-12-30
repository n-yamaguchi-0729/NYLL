/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Ramification.RamificationIndexEqRamificationIdxFiberCenter
public import Nyll.AlgebraicCurves.Places.NormTrace.ResidueTrace
public import Nyll.AlgebraicCurves.Places.Ramification.FiberCenterResidueComparison
public import Nyll.AlgebraicCurves.Places.Ramification.LeOrdIffMemPowFiberCenter
public import Nyll.AlgebraicCurves.Places.Orders.EqOrdAddHom
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Ramification.InertiaDegEqOneIsRational
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.Trace.Quotient

import StacksFrontier.RingTheory.Trace.CokernelAnnihilation

/-! # Reduction of the field trace at a rational place with rational fibre -/

@[expose] public section

namespace AlgebraicCurve.Place

/-- Integrality and evaluation of the trace at a rational place with rational fibre. -/
theorem mem_and_evalAt_trace_eq_sum_fiber
    {K F F' : Type*} [Field K] [Field F]
    [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F'] [HasPrincipalDivisors K F']
    (v : Place K F) (hv : v.IsRational) (hrat : ∀ w ∈ v.fiber F', Place.IsRational w)
    (f : F') (hf : f ≠ 0) (hord : ∀ w ∈ v.fiber F', 0 ≤ w.ord f) :
    Algebra.trace F F' f ∈ v.toValuationSubring ∧
      v.evalAt (Algebra.trace F F' f) = ∑ w ∈ v.fiber F', w.ramificationIndex F • w.evalAt f := by
  classical
  obtain ⟨c, rfl⟩ := v.exists_integralClosureAt_of_forall_mem fun w hw =>
    (w.mem_iff_ord_nonneg hf).mpr (hord w (Place.mem_fiber.mpr hw))
  let A := v.toValuationSubring
  let a := Stacks.Trace.integralTrace A F (L := F') c
  have htrace : algebraMap A F a =
      Algebra.trace F F' (algebraMap (integralClosureAt F' v) F' c) :=
    Stacks.Trace.algebraMap_integralTrace A F c
  have ha : a = Algebra.trace A (integralClosureAt F' v) c := by
    apply IsFractionRing.injective A F
    have h := Algebra.algebraMap_intTrace (A := A) (K := F) (L := F')
      (B := integralClosureAt F' v) c
    rw [Algebra.intTrace_eq_trace] at h
    exact htrace.trans h.symm
  rw [← htrace]
  refine ⟨a.property, ?_⟩
  change v.evalAt (a : F) = _
  rw [v.evalAt_of_mem a.property]
  change v.residueInv (IsLocalRing.residue A a) = _
  let e : K ≃+* v.ResidueField := RingEquiv.ofBijective (algebraMap K v.ResidueField)
    ⟨(algebraMap K v.ResidueField).injective, hv⟩
  have hinv (y : v.ResidueField) : v.residueInv y = e.symm y :=
    (algebraMap K v.ResidueField).injective
      ((v.algebraMap_residueInv hv y).trans (e.apply_symm_apply y).symm)
  rw [hinv, ha, ResidueTrace.Assembly.residue_trace_eq_sum_evalAt hv hrat c, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [map_nsmul]
  exact congrArg (w.ramificationIndex F • ·) (e.symm_apply_apply _)

/-- The residue trace for an element of order zero at every place in the fibre. -/
theorem evalAt_trace_eq_sum_fiber {K F F' : Type*} [Field K] [Field F]
    [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F'] [HasPrincipalDivisors K F']
    (v : Place K F) (hv : v.IsRational) (hrat : ∀ w ∈ v.fiber F', Place.IsRational w)
    (f : F') (hf : f ≠ 0) (hord : ∀ w ∈ v.fiber F', w.ord f = 0) :
    v.evalAt (Algebra.trace F F' f) = ∑ w ∈ v.fiber F', w.ramificationIndex F • w.evalAt f :=
  (v.mem_and_evalAt_trace_eq_sum_fiber hv hrat f hf (fun w hw => (hord w hw).ge)).2

end AlgebraicCurve.Place
