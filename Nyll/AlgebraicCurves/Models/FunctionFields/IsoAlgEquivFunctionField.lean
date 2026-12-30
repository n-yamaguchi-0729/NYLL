/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveCurveModelIsoFunctionFieldGermEq
public import Nyll.AlgebraicCurves.Models.FunctionFields.CurveModelIsoFieldEquivSymmFunctionFieldGermEq

import Nyll.AlgebraicCurves.Models.Construction.WithFieldIdentification

/-! # Realizing function field coordinates on the original curve -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicCurve

theorem AlgebraicCurve.exists_curveModel_iso_of_algEquiv_functionField
    (k : Type) [Field k] [IsAlgClosed k] (Y : Scheme.{0}) (πY : Y ⟶ Spec (CommRingCat.of k))
    [IsIntegral Y] [IsProper πY] [SmoothOfRelativeDimension 1 πY]
    (L : Type) [Field L] [Algebra k L]
    (ι : L ≃+* Y.functionField) (hι : ∀ a : k, ι (algebraMap k L a) = baseToFunctionField πY a) :
    ∃ (M : CurveModel k L) (e : M.C ≅ Y), e.hom ≫ πY = M.toBase ∧
      ∀ (U : Y.Opens) [Nonempty (Scheme.Opens.toScheme U)] [Nonempty (Scheme.Opens.toScheme (e.hom
        ⁻¹ᵁ U))]
        (t : Γ(Y, U)),
        M.ffEquiv.symm (M.C.germToFunctionField (e.hom ⁻¹ᵁ U) ((e.hom.app U).hom t)) = ι.symm
          (Y.germToFunctionField U t) := by
  exact ⟨CurveModel.withFieldIdentification πY ι hι, Iso.refl Y, Category.id_comp πY,
    fun _ _ _ _ => rfl⟩
