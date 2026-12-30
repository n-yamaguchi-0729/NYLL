/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFinrankH1SectionsOfUnitEqFinrankH0EqOne
import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusFFRatFuncEqZeroAlgClosed
import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Genus.GenusFFEqAlgEquiv
import Nyll.AlgebraicCurves.Geometry.AlgEquivFunctionFieldIso
import Nyll.AlgebraicCurves.Models.EqGenusFFEllSubEllEq

/-! # Cohomology ranks on a rational curve -/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicCurve.CurveModel

theorem finrank_H1_sectionsOf_unit_eq_zero_and_finrank_H0_eq_one_of_ratFunc
    (k : Type u) [Field k] [IsAlgClosed k] (M : CurveModel k (RatFunc k)) (𝒲 :
      M.C.TwoAffineOpenCover) :
    Module.finrank k (𝒲.sectionsOf M.toBase (SheafOfModules.unit M.C.ringCatSheaf :
      M.C.Modules)).H1 = 0 ∧
      Module.finrank k (𝒲.sectionsOf M.toBase (SheafOfModules.unit M.C.ringCatSheaf :
        M.C.Modules)).H0 = 1 := by
  refine Scheme.TwoAffineOpenCover.finrank_H1_sectionsOf_unit_eq_and_finrank_H0_eq_one
    k M.toBase 0 ?_ 𝒲
  intro L _ _ N e baseEq D g rr
  let _ := N.functionFieldAlgebra
  let _ := M.functionFieldAlgebra
  obtain ⟨ι⟩ := nonempty_algEquiv_functionField_of_iso N.toBase M.toBase e baseEq
  calc
    g = genusFF k L := N.eq_genusFF_of_forall_ell_sub_ell_eq rr
    _ = genusFF k (RatFunc k) :=
      genusFF_eq_of_algEquiv (N.ffAlgEquiv.trans (ι.trans M.ffAlgEquiv.symm))
    _ = 0 := genusFF_ratFunc_eq_zero_of_isAlgClosed k

end AlgebraicCurve.CurveModel
