/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.Orders.MemRangeAlgebraMapOrdEqZeroAlgClosed

/-! # Functions of order zero on a curve in characteristic zero -/

@[expose] public section

/-- A function with zero order at every place lies in the algebraically closed base field. -/
theorem AlgebraicCurve.Place.mem_range_algebraMap_of_forall_ord_eq_zero {K F : Type*} [Field
  K] [CharZero K] [Field F] [Algebra K F] [IsAlgClosed K] (j : F) (hj : Transcendental K j)
  [FiniteDimensional (IntermediateField.adjoin K ({j} : Set F)) F] {x : F} (hx : ∀ v : Place K F,
  v.ord x = 0) : x ∈ (algebraMap K F).range :=
  AlgebraicCurve.Place.mem_range_algebraMap_of_forall_ord_eq_zero_of_isAlgClosed j hj hx
