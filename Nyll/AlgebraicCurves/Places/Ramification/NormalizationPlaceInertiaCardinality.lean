/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Ramification.GaloisPlaceFiber
public import Nyll.AlgebraicCurves.Places.Restriction.OrdRestrictAlongEqNatCardAlgHom

/-! # The ramification index equals the actual ideal inertia order -/

@[expose] public section

noncomputable section

open AlgebraicCurve
open AlgebraicCurves.Places.Proofs.Place_ord_restrictAlong_eq_natCard_algHom_of_isGalois

namespace AlgebraicCurve.Place

attribute [local instance] instIsPrimeCenter instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt

/-- For the actual normalization prime selected by a place over algebraically
closed constants, the ideal inertia order is the ramification index of the place. -/
theorem natCard_fiberCenter_inertia_eq_ramificationIndex
    {k F L : Type*} [Field k] [IsAlgClosed k] [Field F] [Field L]
    [Algebra k F] [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    [IsCurveOver k F] [IsCurveOver k L] [FiniteDimensional F L] [IsGalois F L]
    (v : Place k F) (w : Place k L) (hw : w.restrict F = v) :
    let : MulSemiringAction Gal(L/F) (integralClosureAt L v) :=
      IsIntegralClosure.MulSemiringAction v.toValuationSubring F L (integralClosureAt L v)
    Nat.card ((fiberCenter L v hw).asIdeal.inertia Gal(L/F)) = w.ramificationIndex F := by
  intro inertiaAction
  let W : galoisPlaceFiber (L := L) v := ⟨w, hw⟩
  have hstab : MulAction.stabilizer Gal(L/F) W = MulAction.stabilizer Gal(L/F) w := by
    ext σ
    change σ • W = W ↔ σ • w = w
    constructor
    · exact congrArg (fun z : galoisPlaceFiber (L := L) v ↦ z.val)
    · intro h
      apply Subtype.ext
      change σ • w = w
      exact h
  rw [← galoisPlaceFiber_stabilizer_eq_inertia v W, hstab]
  exact ProofAuxKcA.HilbertB.card_stabilizer_eq w (IsCurveOver.deg_eq_one_of_isAlgClosed w)

end AlgebraicCurve.Place
