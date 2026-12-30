/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Semilinear.AlgAutSmulPlace
public import Nyll.AlgebraicCurves.Places.Restriction.AlgEquivEqOneSmulPlaceEq

/-! # Comparison over a common action on constants -/

@[expose] public section

namespace AlgebraicCurve.SemilinearAut

universe u v

theorem eq_of_baseAut_eq_of_forall_smul_place_eq
    {K : Type u} {F : Type v} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [IsCurveOver K F]
    [Algebra.EssFiniteType K F]
    (g g' : SemilinearAut K F) (hb : SemilinearAut.baseAut g = SemilinearAut.baseAut g')
    (h : ∀ v : Place K F, g • v = g' • v) : g = g' := by
  let e := (toRingAut g').symm.trans (toRingAut g)
  have fixed (a : K) : e (algebraMap K F a) = algebraMap K F a := by
    obtain ⟨b, rfl⟩ := (baseAut g').surjective a
    change toRingAut g ((toRingAut g').symm _) = _
    rw [← commutes g' b, RingEquiv.symm_apply_apply, commutes, hb, commutes]
  let σ : F ≃ₐ[K] F := AlgEquiv.ofCommutes (e := e) fixed
  have factor : ofAlgAut σ * g' = g := by
    apply Subtype.ext
    refine Prod.ext (RingEquiv.ext fun x => ?_) ?_
    · exact congrArg (toRingAut g) ((toRingAut g').symm_apply_apply x)
    · change baseAut (ofAlgAut σ * g') = baseAut g
      rw [baseAut_mul, baseAut_ofAlgAut, one_mul, hb]
  have agrees (v : Place K F) : σ • (g' • v) = g' • v := by
    rw [← ofAlgAut_smul_place, ← mul_smul, factor, h]
  have trivial := AlgebraicCurve.AlgEquiv.eq_one_of_forall_smul_place_eq σ fun v => by
    simpa only [smul_inv_smul] using agrees (g'⁻¹ • v)
  rw [trivial, map_one, one_mul] at factor
  exact factor.symm

end AlgebraicCurve.SemilinearAut
