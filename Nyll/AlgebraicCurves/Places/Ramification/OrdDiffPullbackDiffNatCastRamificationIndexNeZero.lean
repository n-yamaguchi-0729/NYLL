/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Basic
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Places.Differentials.DifferentialOrder
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Orders.OrdEqZeroIsAlgebraic
public import Nyll.AlgebraicCurves.Places.Orders.SeparableAdjoinOrdEqOne
public import Nyll.AlgebraicCurves.Differentials.Kaehler.KaehlerRankOneTranscendental
public import Nyll.AlgebraicCurves.Places.Differentials.OrdDiffCoeffDNonnegSeparable

import Nyll.AlgebraicCurves.Differentials.Maps.PullbackDiffSmul
import Nyll.AlgebraicCurves.Places.Differentials.OrdDiffDEqOrdSubAlgebraMapSubOne

/-! # Tame differential pullback in a local parameter -/

public section

open AlgebraicCurve KaehlerDifferential
open AlgebraicCurves.Places.Proofs
open Place_ordDiff_D_eq_ord_sub_algebraMap_sub_one_of_cast_natAbs_ne_zero.CDivJ.TameOrder

theorem _root_.AlgebraicCurve.Place.ordDiff_pullbackDiff_of_natCast_ramificationIndexAlong_ne_zero
  {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [PerfectField K]
    (x₀ : F) [Algebra.IsAlgebraic (IntermediateField.adjoin K ({x₀} : Set F)) F]
    (x : F') [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F')) F']
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (w' : Place K F') {ω : Ω[F⁄K]}
    (hω : ω ≠ 0)
    (he : ((Place.ramificationIndexAlong φ w' : ℕ) : K) ≠ 0) :
    w'.ordDiff (pullbackDiff φ ω)
      = (Place.ramificationIndexAlong φ w' : ℤ) * (w'.restrictAlong φ hφ).ordDiff ω
        + ((Place.ramificationIndexAlong φ w' : ℤ) - 1) := by
  let v := w'.restrictAlong φ hφ
  let t := v.orderUniformizer
  let a := Place.diffCoeff t ω
  have parameter : v.ord t = 1 := v.ord_uniformizer
  have expansion : a • D K F t = ω :=
    Place.diffCoeff_smul_D_of_ord_eq_one x₀ v parameter ω
  have nz : a ≠ 0 := fun zero => hω (expansion.symm.trans (by rw [zero, zero_smul]))
  have order : w'.ord (φ t) = (w'.ramificationIndexAlong φ : ℤ) := by
    rw [Place.ord_restrictAlong φ hφ, parameter, mul_one]
  obtain ⟨regular, shift⟩ := ordDiff_D_of_pos x w'
    (Place.one_le_ramificationIndexAlong φ hφ w') order he
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K ({x} : Set F')) F' :=
    Algebra.IsAlgebraic.of_finite _ _
  calc
    w'.ordDiff (pullbackDiff φ ω) =
        w'.ordDiff (φ a • D K F' (φ t)) := by
      rw [← pullbackDiff_D, ← pullbackDiff_smul, expansion]
    _ = w'.ord (φ a) + ((w'.ramificationIndexAlong φ : ℤ) - 1) := by
      rw [Place.ordDiff_smul_of_perfectField x w' ((map_ne_zero φ).mpr nz) regular, shift]
    _ = _ := congrArg (fun n : ℤ => n + ((w'.ramificationIndexAlong φ : ℤ) - 1))
      (Place.ord_restrictAlong φ hφ w' a)
