/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.InvertibleAdicCycleClass
import Nyll.EtaleCohomology.Classical.DegreeDetection
import Nyll.AlgebraicCurves.Models.Construction.OfSmoothProperCurve
import Nyll.AlgebraicCurves.Models.Divisors.CurveCartierDivisorCoordinates
import Nyll.AlgebraicCurves.Models.Divisors.CurveNativePicardIsoDegree

/-!
# Nonvanishing on a smooth proper curve

Compute the degree of the actual étale H¹ class of an effective divisor
by its local orders. A closed point of its support contributes positively,
including in the nonreduced case.
-/

public section

universe u v

open AlgebraicGeometry CategoryTheory AlgebraicCurve
open EtaleCohomology.Classical

namespace EtaleCohomology.Lefschetz

variable {K : Type u} [Field K] [IsAlgClosed K]

private theorem cartierModulus_degree_pos {F : Type v} [Field F] [Algebra K F]
    (M : CurveModel K F) (I : M.C.IdealSheafData) (hI : I.IsInvertible)
    (hs : (I.support : Set M.C).Nonempty) : 0 < (M.cartierModulus I hI).degree := by
  classical
  have : IsCurveOver K F := isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one
    M.toBase M.ffEquiv M.ffEquiv_algebraMap
  have : JacobsonSpace M.C := LocallyOfFiniteType.jacobsonSpace M.toBase
  obtain ⟨x, hx, hclosed⟩ := nonempty_inter_closedPoints hs I.support.isClosed.isLocallyClosed
  let w := M.placeEquiv ⟨x, hclosed⟩
  let D := M.cartierModulus I hI
  have hw : D w ≠ 0 := by
    intro hz
    have h := (M.cartierModulus_eq_zero_iff I hI w).mp hz
    dsimp only [w] at h
    rw [Equiv.symm_apply_apply] at h
    exact h hx
  change 0 < ∑ z ∈ D.toDivisor.support, D.toDivisor z * (z.deg : ℤ)
  simp only [Modulus.toDivisor_apply, IsCurveOver.deg_eq_one_of_isAlgClosed,
    Nat.cast_one, mul_one]
  apply Finset.sum_pos'
  · intro z _
    exact Int.natCast_nonneg _
  · refine ⟨w, Finsupp.mem_support_iff.mpr ?_, ?_⟩
    · exact Nat.cast_ne_zero.mpr hw
    · exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hw)

variable {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of K))
    [IsProper p] [SmoothOfRelativeDimension 1 p] (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : IsUnit (ℓ : K))

/-- The rational cycle class of any nonempty effective Cartier divisor on
the given smooth proper integral curve is nonzero. -/
theorem rationalEffectiveCartierCycleClass_ne_zero_of_curve
    (D : Scheme.EffectiveCartierDivisor X) (hs : (D.val.support : Set X).Nonempty) :
    rationalEffectiveCartierCycleClass p ℓ hℓ D ≠ 0 := by
  let : Algebra K X.functionField := (baseToFunctionField p).toAlgebra
  let M := CurveModel.ofSmoothProperCurve p
  have he : M.multiplicativeGroupH1Degree (effectiveCartierMultiplicativeGroupH1 D) =
      (M.cartierModulus D.val D.property.isInvertible).degree := by
    refine (M.multiplicativeGroupH1Degree_connecting (effectiveCartierGenericUnitH0 D)).trans ?_
    exact congrArg Divisor.degree
      (M.genericUnitDivisorH0Equiv_cartier D.val D.property.isInvertible)
  exact rationalKummerBoundary_ne_zero_of_degree p ℓ hℓ M.multiplicativeGroupH1Degree
    (effectiveCartierMultiplicativeGroupH1 D)
    (he.symm ▸ (cartierModulus_degree_pos M D.val D.property.isInvertible hs).ne')

end EtaleCohomology.Lefschetz
