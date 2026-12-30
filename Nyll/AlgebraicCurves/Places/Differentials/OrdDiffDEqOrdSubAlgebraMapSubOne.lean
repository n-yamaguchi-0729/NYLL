/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Basic
public import Nyll.AlgebraicCurves.Places.Differentials.DifferentialOrder
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Orders.OrdEqZeroIsAlgebraic
public import Nyll.AlgebraicCurves.Places.Orders.SeparableAdjoinOrdEqOne
public import Nyll.AlgebraicCurves.Differentials.Kaehler.KaehlerRankOneTranscendental
public import Nyll.AlgebraicCurves.Places.Differentials.OrdDiffCoeffDNonnegSeparable
import Nyll.AlgebraicCurves.Places.Differentials.MulDiffCoeffDDivMemEvalAtEqIntCastOrd
import Nyll.AlgebraicCurves.Places.Differentials.OrdSubOneLeOrdDiffDPerfectField

/-! # Tame orders of exact differentials

The normalized logarithmic coefficient reduces to the signed order.
If this integer survives in the base field, the coefficient is a unit.
The same computation treats zeros and poles.
-/

public section

namespace AlgebraicCurves.Places.Proofs
namespace Place_ordDiff_D_eq_ord_sub_algebraMap_sub_one_of_cast_natAbs_ne_zero
namespace CDivJ.TameOrder

open AlgebraicCurve KaehlerDifferential

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem diffCoeff_eq_of_eq_smul {t : F} (hDt : D K F t ≠ 0) {ω : Ω[F⁄K]} {g : F}
    (h : ω = g • D K F t) : Place.diffCoeff t ω = g := by
  exact smul_left_injective F hDt ((Place.diffCoeff_smul_D ⟨g, h⟩).trans h)

variable [PerfectField K]

private theorem tame_coefficient (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (v : Place K F) {f : F} (hf : f ≠ 0) (tame : (v.ord f : K) ≠ 0) :
    Place.diffCoeff v.orderUniformizer (D K F f) ≠ 0 ∧
      v.ordDiff (D K F f) = v.ord f - 1 := by
  let a := Place.diffCoeff v.orderUniformizer (D K F f)
  let u := v.orderUniformizer * a / f
  have ht := v.ord_uniformizer
  obtain ⟨regular, value⟩ :=
    Place.mul_diffCoeff_D_div_mem_and_evalAt_eq_intCast_ord x v ht hf
  have nonzero : v.evalAt u ≠ 0 := value.trans_ne tame
  have nz : u ≠ 0 := by
    intro zero
    apply nonzero
    rw [zero]
    simpa only [map_zero] using v.evalAt_algebraMap 0
  have unit : v.ord u = 0 := le_antisymm
    (le_of_not_gt fun pos => nonzero (v.evalAt_eq_zero_of_ord_pos nz pos))
    (v.ord_nonneg_of_mem regular)
  have ha : a ≠ 0 := by
    intro zero
    exact nz (by unfold u; rw [zero, mul_zero, zero_div])
  refine ⟨ha, ?_⟩
  change v.ord a = v.ord f - 1
  unfold u at unit
  erw [v.ord_parameter_mul_div ht ha hf] at unit
  omega

theorem exists_good_coeff (x : F) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (w : Place K F) {s : F} {e : ℕ} (hepos : 0 < e) (hords : w.ord s = (e : ℤ))
    (he : ((e : ℕ) : K) ≠ 0) :
    ∃ g₀ : F, g₀ ≠ 0 ∧ D K F s = g₀ • D K F w.orderUniformizer ∧ w.ord g₀ = (e : ℤ) - 1 := by
  have nz : s ≠ 0 := by
    rintro rfl
    rw [w.ord_zero] at hords
    omega
  have survives : (w.ord s : K) ≠ 0 := by
    rwa [hords, Int.cast_natCast]
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨nonzero, order⟩ := tame_coefficient x w nz survives
  exact ⟨_, nonzero, (Place.diffCoeff_smul_D_of_ord_eq_one x w
    (w.ord_uniformizer) _).symm, by rwa [hords] at order⟩

theorem ordDiff_D_of_pos (x : F) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (w : Place K F) {s : F} {e : ℕ} (hepos : 0 < e) (hords : w.ord s = (e : ℤ))
    (he : ((e : ℕ) : K) ≠ 0) :
    D K F s ≠ 0 ∧ w.ordDiff (D K F s) = (e : ℤ) - 1 := by
  obtain ⟨a, nz, expansion, order⟩ := exists_good_coeff x w hepos hords he
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  have basis := Place.D_ne_zero_of_ord_eq_one x w
    (w.ord_uniformizer)
  erw [expansion, Place.ordDiff_def, diffCoeff_eq_of_eq_smul basis (g := a) rfl]
  exact ⟨smul_ne_zero nz basis, order⟩

theorem ordDiff_D_of_ne_zero (x : F) [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F))
  F]
    (w : Place K F) {f : F} (hf : w.ord f ≠ 0) (ht : (((w.ord f).natAbs : ℕ) : K) ≠ 0) :
    w.ordDiff (D K F f) = w.ord f - 1 := by
  have nz : f ≠ 0 := fun h => hf (by rw [h, w.ord_zero])
  refine (tame_coefficient x w nz ?_).2
  rcases Int.natAbs_eq (w.ord f) with pos | neg
  · rwa [pos, Int.cast_natCast]
  · rw [neg, Int.cast_neg, Int.cast_natCast]
    exact neg_ne_zero.mpr ht

end CDivJ.TameOrder

open CDivJ.TameOrder in
theorem _root_.AlgebraicCurve.Place.ordDiff_D_eq_ord_sub_algebraMap_sub_one_of_cast_natAbs_ne_zero
    {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K] (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    (v : AlgebraicCurve.Place K F) {f : F} {c : K}
    (hfc : v.ord (f - algebraMap K F c) ≠ 0)
    (htame : (((v.ord (f - algebraMap K F c)).natAbs : ℕ) : K) ≠ 0) :
    v.ordDiff (KaehlerDifferential.D K F f) = v.ord (f - algebraMap K F c) - 1 := by
  have shift : KaehlerDifferential.D K F (f - algebraMap K F c) =
      KaehlerDifferential.D K F f := by
    rw [Derivation.map_sub, Derivation.map_algebraMap, sub_zero]
  exact (congrArg v.ordDiff shift.symm).trans (ordDiff_D_of_ne_zero x v hfc htame)

end Place_ordDiff_D_eq_ord_sub_algebraMap_sub_one_of_cast_natAbs_ne_zero
end AlgebraicCurves.Places.Proofs
