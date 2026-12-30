module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Rational.FiniteOrder

/-!
# Place ramification Index Along eq ord sub of restrict Along eq place Of Point
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Place_ramificationIndexAlong_eq_ord_sub_of_restrictAlong_eq_placeOfPoint
open _root_.AlgebraicCurve
open _root_.AlgebraicCurve.RationalFunctionField

theorem
  _root_.AlgebraicCurve.Place.ramificationIndexAlong_eq_ord_sub_of_restrictAlong_eq_placeOfPoint {K
  F : Type*} [Field K] [Field F] [Algebra K F] (φ : RatFunc K →ₐ[K] F)
  (hφ : φ.toRingHom.IsIntegral) (w : AlgebraicCurve.Place K F) (a : K) (hwa : w.restrictAlong φ hφ
  = AlgebraicCurve.RationalFunctionField.placeOfPoint K a) :
    (AlgebraicCurve.Place.ramificationIndexAlong φ w : ℤ) =
      w.ord (φ (RatFunc.X : RatFunc K) - algebraMap K F a) := by
  let z := algebraMap (Polynomial K) (RatFunc K) (Polynomial.X - Polynomial.C a)
  have order : (w.restrictAlong φ hφ).ord z = 1 := by
    rw [hwa, placeOfPoint_eq_ofHeightOneSpectrum]
    exact ord_ofHeightOneSpectrum_of_span _ (Polynomial.X_sub_C_ne_zero a) rfl
  have image : φ z = φ (RatFunc.X : RatFunc K) - algebraMap K F a := by
    have hz : z = RatFunc.X - algebraMap K (RatFunc K) a := by
      unfold z
      rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    rw [hz, map_sub, AlgHom.commutes]
  rw [← image, Place.ord_restrictAlong φ hφ w z, order, mul_one]

end Place_ramificationIndexAlong_eq_ord_sub_of_restrictAlong_eq_placeOfPoint
end AlgebraicCurves.Places.Proofs
end ProofImplementation
