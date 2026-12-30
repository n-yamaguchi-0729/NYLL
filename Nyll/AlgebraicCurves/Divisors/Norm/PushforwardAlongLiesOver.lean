/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.ConstantExtension.ComapAlgebraMapEqConstantExtensionAlgClosed
public import Nyll.AlgebraicCurves.Places.Basic

import Nyll.AlgebraicCurves.Divisors.Maps.PullbackLiesOverLiesOver
import Nyll.AlgebraicCurves.Places.Ramification.InertiaDegEqOneIsRational

/-!
# Pushforward after extending the constants

The extended support is exactly the image under the unique lift of places.
Reindexing once gives a coefficient formula valid even outside the image.
-/

public section

namespace AlgebraicCurves.Divisors.Proofs.Divisor_pushforwardAlong_liesOver_of_liesOver

open _root_.AlgebraicCurve

namespace AlgebraicCurve
open _root_.AlgebraicCurve
namespace HBCAux
open _root_.AlgebraicCurve

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

theorem mem_restrictAlong_iff (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)
    (w : Place K F') (f : F) :
    f ∈ (w.restrictAlong φ hφ).toValuationSubring ↔ φ f ∈ w.toValuationSubring :=
  Iff.rfl

theorem inertiaDegAlong_eq_one [IsAlgClosed K] [IsCurveOver K F] [IsCurveOver K F']
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (w : Place K F') :
    w.inertiaDegAlong φ hφ = 1 := by
  let : Algebra F F' := algebraAlong φ
  have : IsScalarTower K F F' := isScalarTower_along φ
  have : Algebra.IsIntegral F F' := isIntegral_along φ hφ
  exact ((w.isRational_iff_restrict_and_inertiaDeg_one (F := F)).mp
    (w.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed w))).2

theorem pushforwardAlong_apply [IsAlgClosed K] [IsCurveOver K F] [IsCurveOver K F'] [DecidableEq
  (Place K F)]
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (D : Divisor K F') (v : Place K F) :
    Divisor.pushforwardAlong φ hφ D v = ∑ w ∈ D.support, if w.restrictAlong φ hφ = v then D w else
      0 := by
  let : Algebra F F' := algebraAlong φ
  have : IsScalarTower K F F' := isScalarTower_along φ
  have : Algebra.IsIntegral F F' := isIntegral_along φ hφ
  change Divisor.pushforward F D v = _
  rw [Divisor.pushforward_apply]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [show w.inertiaDeg F = 1 from inertiaDegAlong_eq_one φ hφ w, Nat.cast_one, mul_one] ; rfl

end AlgebraicCurve.HBCAux

theorem _root_.AlgebraicCurve.Divisor.pushforwardAlong_liesOver_of_liesOver
    (K F F' E FE F'E : Type*) [Field K] [Field F] [Field F'] [Field E] [Field FE] [Field F'E]
    [Algebra K F] [Algebra K F'] [Algebra K E] [Algebra E FE] [Algebra F FE] [Algebra K FE]
      [IsScalarTower K E FE] [IsScalarTower K F FE]
    [Algebra E F'E] [Algebra F' F'E] [Algebra K F'E] [IsScalarTower K E F'E] [IsScalarTower K F'
      F'E]
    [IsAlgClosed K] [CharZero K] [IsAlgClosed E]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional ↥(IntermediateField.adjoin K ({x} : Set
      F)) F)
    (hfg' : ∃ x : F', Transcendental K x ∧ FiniteDimensional ↥(IntermediateField.adjoin K ({x} :
      Set F')) F')
    (hfgE : ∃ x : FE, Transcendental E x ∧ FiniteDimensional ↥(IntermediateField.adjoin E ({x} :
      Set FE)) FE)
    (hfgE' : ∃ x : F'E, Transcendental E x ∧ FiniteDimensional ↥(IntermediateField.adjoin E ({x} :
      Set F'E)) F'E)
    [AlgebraicCurve.IsCurveOver K F] [AlgebraicCurve.IsCurveOver K F'] [AlgebraicCurve.IsCurveOver
      E FE] [AlgebraicCurve.IsCurveOver E F'E]
    (hgen : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    (hgen' : IntermediateField.adjoin E (Set.range (algebraMap F' F'E)) = ⊤)
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (φE : FE →ₐ[E] F'E) (hφE :
      φE.toRingHom.IsIntegral)
    (hcomm : ∀ f : F, φE (algebraMap F FE f) = algebraMap F' F'E (φ f))
    (D : AlgebraicCurve.Divisor K F') (DE : AlgebraicCurve.Divisor E F'E)
    (hover : ∀ (w' : AlgebraicCurve.Place E F'E) (w : AlgebraicCurve.Place K F'),
      w'.toValuationSubring.comap (algebraMap F' F'E) = w.toValuationSubring → DE w' = D w)
    (hoff : ∀ w' : AlgebraicCurve.Place E F'E,
      (∀ w : AlgebraicCurve.Place K F', w'.toValuationSubring.comap (algebraMap F' F'E) ≠
        w.toValuationSubring) → DE w' = 0) :
    (∀ (v' : AlgebraicCurve.Place E FE) (v : AlgebraicCurve.Place K F),
        v'.toValuationSubring.comap (algebraMap F FE) = v.toValuationSubring →
        AlgebraicCurve.Divisor.pushforwardAlong φE hφE DE v' =
          AlgebraicCurve.Divisor.pushforwardAlong φ hφ D v) ∧
    (∀ v' : AlgebraicCurve.Place E FE,
        (∀ v : AlgebraicCurve.Place K F, v'.toValuationSubring.comap (algebraMap F FE) ≠
          v.toValuationSubring) →
        AlgebraicCurve.Divisor.pushforwardAlong φE hφE DE v' = 0) := by
  classical
  let extPlace := Place.exists_comap_algebraMap_eq_of_constantFieldExtension_of_isAlgClosed
    K F' E F'E hfg' hfgE' hgen'
  let i (w : Place K F') := (extPlace w).choose
  have over (w : Place K F') :
      (i w).toValuationSubring.comap (algebraMap F' F'E) = w.toValuationSubring :=
    (extPlace w).choose_spec.1
  have coeff (w : Place K F') : DE (i w) = D w := hover _ _ (over w)
  have inj : Function.Injective i := by
    intro x y eq
    exact Place.ext ((over x).symm.trans
      ((congrArg (fun W : Place E F'E => W.toValuationSubring.comap (algebraMap F' F'E))
        eq).trans (over y)))
  have support : DE.support = D.support.image i := by
    ext W
    rw [Finsupp.mem_support_iff, Finset.mem_image]
    constructor
    · intro ne
      have somePlace : ∃ w : Place K F', W.toValuationSubring.comap (algebraMap F' F'E) =
          w.toValuationSubring := by
        by_contra! absent
        exact ne (hoff W absent)
      obtain ⟨w, hw⟩ := somePlace
      exact ⟨w, Finsupp.mem_support_iff.mpr ((hover W w hw) ▸ ne),
        ((extPlace w).choose_spec.2.2 W hw).symm⟩
    · rintro ⟨w, hw, rfl⟩
      rw [coeff]
      exact Finsupp.mem_support_iff.mp hw
  have square (w : Place K F') :
      ((i w).restrictAlong φE hφE).toValuationSubring.comap (algebraMap F FE) =
        (w.restrictAlong φ hφ).toValuationSubring :=
    (Place.comap_restrictAlong_square φ φE hφE hcomm (i w)).trans
      (congrArg (fun R : ValuationSubring F' => R.comap φ.toRingHom) (over w))
  have formula (V : Place E FE) :
      Divisor.pushforwardAlong φE hφE DE V =
        ∑ w ∈ D.support, if (i w).restrictAlong φE hφE = V then D w else 0 := by
    rw [AlgebraicCurve.HBCAux.pushforwardAlong_apply, support, Finset.sum_image inj.injOn]
    simp only [coeff]
  constructor
  · intro V v hv
    obtain ⟨_, _, _, uniq⟩ :=
      Place.exists_comap_algebraMap_eq_of_constantFieldExtension_of_isAlgClosed
        K F E FE hfg hfgE hgen v
    rw [formula, AlgebraicCurve.HBCAux.pushforwardAlong_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    have test : (i w).restrictAlong φE hφE = V ↔ w.restrictAlong φ hφ = v := by
      constructor
      · intro eq
        apply Place.ext
        rw [← square, eq, hv]
      · intro eq
        exact (uniq ((i w).restrictAlong φE hφE) (by rw [square, eq])).trans (uniq V hv).symm
    simp only [test]
  · intro V absent
    rw [formula]
    refine Finset.sum_eq_zero fun w _ => ite_eq_right ?_
    intro eq
    apply absent (w.restrictAlong φ hφ)
    rw [← eq, square]

end AlgebraicCurves.Divisors.Proofs.Divisor_pushforwardAlong_liesOver_of_liesOver
