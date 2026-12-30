/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Places.Basic
import Nyll.AlgebraicCurves.Models.Divisors.StalkModulusComparison

/-! # A unit section has order zero at every point of its domain -/

public section

open CategoryTheory AlgebraicGeometry

theorem
  AlgebraicCurve.CurveModel.ord_placeOfPoint_ffEquiv_symm_germToFunctionField_eq_zero_of_isUnit
    {K : Type} [Field K] {L : Type} [Field L] [Algebra K L] (Mc : AlgebraicCurve.CurveModel K L)
    (U : Mc.C.Opens) (P : closedPoints Mc.C) (hP : P.val ∈ U)
    [Nonempty (Scheme.Opens.toScheme U)] (s : Γ(Mc.C, U)) (hs : IsUnit s) :
    (Mc.placeOfPoint P).ord (Mc.ffEquiv.symm (Mc.C.germToFunctionField U s)) = 0 := by
  let g := Mc.C.presheaf.germ U P.val hP
  have unit : IsUnit (Mc.stalkValuationEquiv P (g s)) :=
    (hs.map g.hom).map (Mc.stalkValuationEquiv P)
  have eval : Mc.C.germToFunctionField U s =
      algebraMap (Mc.C.presheaf.stalk P.val) Mc.C.functionField (g s) :=
    IsScalarTower.algebraMap_apply Γ(Mc.C, U) (Mc.C.presheaf.stalk ((⟨P.val, hP⟩ : U) : Mc.C))
      Mc.C.functionField s
  rw [eval, ← Mc.stalkValuationEquiv_coe P (g s)]
  exact (Mc.placeOfPoint P).ord_coe_unit unit.unit
