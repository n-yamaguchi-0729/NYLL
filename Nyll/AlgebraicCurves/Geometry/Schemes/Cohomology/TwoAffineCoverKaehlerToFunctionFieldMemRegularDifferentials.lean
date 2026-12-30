/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Kaehler.FunctionField
public import Nyll.AlgebraicCurves.Differentials.Regular.Regular
public import Nyll.AlgebraicCurves.Differentials.Kaehler.KaehlerToFunctionFieldEqSmulDCoord
public import Nyll.AlgebraicCurves.Places.Restriction.PlacesOfUnionEqUnivSupEqTop
public import Nyll.AlgebraicCurves.Geometry.Schemes.Smooth.SmoothOfRelativeDimensionDVRStalkIsClosed
public import Nyll.AlgebraicCurves.Models.Points.Places

/-! # Testing a differential at the centre of each place -/

public section
universe u

open CategoryTheory AlgebraicGeometry AlgebraicCurve

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

theorem kaehlerToFunctionField_mem_regularDifferentials
    {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover)
    (c : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [IsProper c] [SmoothOfRelativeDimension 1 c] [Nonempty 𝒱.U0] [Nonempty 𝒱.U1]
    (ω : (𝒱.kaehlerSections c).H0) :
    let := (baseToFunctionField c).toAlgebra
    kaehlerToFunctionField c 𝒱.U0 ω.val.1 ∈ regularDifferentials k X.functionField := by
  intro coeff
  apply mem_regularDifferentials_iff.mpr
  intro v
  obtain ⟨x, closed, rangeEq⟩ := exists_closedPoint_range_stalk_eq c v
  have covered : x ∈ 𝒱.U0 ∨ x ∈ 𝒱.U1 := by
    change x ∈ 𝒱.U0 ⊔ 𝒱.U1
    rw [𝒱.sup_eq_top]
    trivial
  rcases covered with left | right
  · exact exists_kaehlerToFunctionField_eq_smul_dCoord_of_mem_placesOf c 𝒱.U0 ω.val.1 v
      ⟨x, left, closed, rangeEq⟩
  · have generic (U : X.Opens) [Nonempty U] : genericPoint X ∈ U := by
      obtain ⟨⟨y, hy⟩⟩ := (inferInstance : Nonempty U)
      exact ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr ⟨y, trivial, hy⟩
    have : Nonempty (𝒱.U0 ⊓ 𝒱.U1 : X.Opens) := ⟨⟨genericPoint X, generic 𝒱.U0, generic 𝒱.U1⟩⟩
    rw [𝒱.kaehlerToFunctionField_fst_eq_snd_of_mem_H0 c ω]
    exact exists_kaehlerToFunctionField_eq_smul_dCoord_of_mem_placesOf c 𝒱.U1 ω.val.2 v
      ⟨x, right, closed, rangeEq⟩

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
