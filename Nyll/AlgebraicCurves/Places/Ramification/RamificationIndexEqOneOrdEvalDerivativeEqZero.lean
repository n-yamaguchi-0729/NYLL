/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.Places.Basic

import Nyll.AlgebraicCurves.Places.Ramification.FiniteRamification

/-! # Unramified places from an integral equation with a simple root -/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Place_ramificationIndexAlong_eq_one_of_ord_eval_derivative_eq_zero

open Polynomial

namespace AlgebraicCurve
open _root_.AlgebraicCurve
namespace Place
open _root_.AlgebraicCurve.Place
namespace SimpleRootEngineAux
open _root_.AlgebraicCurve.Place
open _root_.AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (v : AlgebraicCurve.Place K F)

theorem isUnit_of_ord_eq_zero (y : v.toValuationSubring) (hy0 : y ≠ 0) (h : v.ord (y : F) = 0) :
    IsUnit y := by
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, ne_eq, IsLocalRing.residue_eq_zero_iff]
  intro mem
  rcases (v.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos y.property).mp mem with zero | pos
  · exact hy0 (Subtype.ext zero)
  · exact (ne_of_gt pos) h

theorem residue_eq_zero_of_ord_pos (y : v.toValuationSubring) (h : 0 < v.ord (y : F)) :
    IsLocalRing.residue v.toValuationSubring y = 0 := by
  exact (IsLocalRing.residue_eq_zero_iff _).mpr
    ((v.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos y.property).mpr (.inr h))

theorem ord_eq_zero_of_residue_ne_zero (y : v.toValuationSubring)
    (h : IsLocalRing.residue v.toValuationSubring y ≠ 0) :
    v.ord (y : F) = 0 ∧ (y : F) ≠ 0 := by
  refine ⟨le_antisymm (le_of_not_gt fun pos => h (residue_eq_zero_of_ord_pos v y pos))
    (v.ord_nonneg_of_mem y.property), fun zero => h ?_⟩
  rw [show y = 0 from Subtype.ext zero, map_zero]

end AlgebraicCurve.Place.SimpleRootEngineAux

open _root_.AlgebraicCurve AlgebraicCurve _root_.AlgebraicCurve.Place AlgebraicCurve.Place in
theorem _root_.AlgebraicCurve.Place.ramificationIndexAlong_eq_one_of_ord_eval_derivative_eq_zero
    {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (w : AlgebraicCurve.Place K F')
    (z : F') (hgen : ∀ x : F', ∃ p : Polynomial F, Polynomial.eval₂ φ.toRingHom z p = x)
    (g : Polynomial F) (hg : g.Monic)
    (hgO : ∀ i : ℕ, 0 ≤ (w.restrictAlong φ hφ).ord (g.coeff i))
    (hgz : Polynomial.eval₂ φ.toRingHom z g = 0)
    (hne : Polynomial.eval₂ φ.toRingHom z (Polynomial.derivative g) ≠ 0)
    (hsimple : w.ord (Polynomial.eval₂ φ.toRingHom z (Polynomial.derivative g)) = 0) :
    AlgebraicCurve.Place.ramificationIndexAlong φ w = 1 := by
  let : Algebra F F' := algebraAlong φ
  have : IsScalarTower K F F' := isScalarTower_along φ
  have : Algebra.IsIntegral F F' := isIntegral_along φ hφ
  have gen : Algebra.adjoin F {z} = ⊤ := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact top_unique fun x _ => hgen x
  have intF : IsIntegral F z := Algebra.IsIntegral.isIntegral z
  have topField : IntermediateField.adjoin F {z} = ⊤ := by
    apply IntermediateField.toSubalgebra_injective
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic intF.isAlgebraic,
      gen, IntermediateField.top_toSubalgebra]
  have : FiniteDimensional F F' := by
    have fin := IntermediateField.adjoin.finiteDimensional intF
    rw [topField] at fin
    exact (IntermediateField.topEquiv (F := F) (E := F')).toLinearEquiv.finiteDimensional
  let v := w.restrict F
  let A := v.toValuationSubring
  let : Algebra A F' := valuationSubringAlgebra F' v
  have : IsScalarTower A F F' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have liftable : g ∈ lifts (algebraMap A F) := by
    rw [lifts_iff_coeff_lifts]
    exact fun i => ⟨⟨g.coeff i, v.integral_iff_order.mpr (hgO i)⟩, rfl⟩
  obtain ⟨G, baseChange, -, monic⟩ := lifts_and_degree_eq_and_monic liftable hg
  have root : aeval z G = 0 := by
    rw [← aeval_map_algebraMap F, baseChange]
    exact hgz
  have integral : IsIntegral A z := ⟨G, monic, root⟩
  have minimal := minpoly.isIntegrallyClosed_eq_field_fractions' F integral
  have : Module.IsTorsionFree A F' := Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((algebraMap F F').injective.comp
      (show Function.Injective (algebraMap A F) from Subtype.val_injective))
  obtain ⟨Q, factor⟩ := minpoly.isIntegrallyClosed_dvd integral root
  -- At the root, differentiation drops the term containing the minimal polynomial.
  have product : aeval z (derivative g) =
      aeval z (derivative (minpoly F z)) * aeval z Q := by
    rw [← baseChange, derivative_map, aeval_map_algebraMap, minimal, derivative_map,
      aeval_map_algebraMap, factor, derivative_mul, map_add, map_mul, map_mul,
      minpoly.aeval, zero_mul, add_zero]
  change aeval z (derivative g) ≠ 0 at hne
  change w.ord (aeval z (derivative g)) = 0 at hsimple
  rw [product] at hne hsimple
  obtain ⟨left, right⟩ := mul_ne_zero_iff.mp hne
  have sep : IsSeparable F z := by
    apply (separable_iff_derivative_ne_zero (minpoly.irreducible intF)).mpr
    intro zero
    exact left (by rw [zero, map_zero])
  have : Algebra.IsSeparable F F' := by
    have fieldSep := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F F').mpr sep
    rw [topField] at fieldSep
    exact AlgEquiv.Algebra.isSeparable IntermediateField.topEquiv
  have regular (q : A[X]) : 0 ≤ w.ord (aeval z q) := by
    have sub : Algebra.adjoin A {z} ≤ integralClosure A F' :=
      Algebra.adjoin_le (Set.singleton_subset_iff.mpr integral)
    exact w.ord_nonneg_of_mem (forall_mem_of_restrict_eq (rfl : w.restrict F = v)
      ⟨aeval z q, sub (aeval_mem_adjoin_singleton A z)⟩)
  apply ramificationIndex_eq_one_of_minpoly_derivative_unit w z gen
  · intro i
    rw [minimal, coeff_map]
    exact ((minpoly A z).coeff i).property
  · rw [w.ord_mul left right] at hsimple
    rw [minimal, derivative_map, aeval_map_algebraMap] at hsimple ⊢
    exact le_antisymm (by have := regular Q; omega) (regular _)

end AlgebraicCurves.Places.Proofs.Place_ramificationIndexAlong_eq_one_of_ord_eval_derivative_eq_zero
end ProofImplementation
