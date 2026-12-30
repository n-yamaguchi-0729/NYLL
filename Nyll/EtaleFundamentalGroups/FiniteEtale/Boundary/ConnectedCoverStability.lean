/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.Boundary.ConnectedCoverGenericComponents
public import Nyll.SchemeTheory.Divisors.IntegerBoundaryComponents
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Boundary.ConnectedCoverCondition
public import Nyll.SchemeTheory.Divisors.ArithmeticBoundaryEtale
public import Nyll.SchemeTheory.Divisors.CartierEtale
public import Nyll.SchemeTheory.Divisors.EtaleRegularity
public import Nyll.SchemeTheory.Divisors.HorizontalEtale
public import Mathlib.AlgebraicGeometry.Limits

/-!
# Stability of arithmetic boundary conditions under finite étale covers

Horizontality, regularity along the support, the residue-characteristic-two crossing condition
and geometric integrality of the generic components persist under connected finite étale
pullback.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.FiniteEtale

open AlgebraicGeometry.CartierBoundary

namespace EtaleFundamentalGroups.CartierBoundary

variable {X : Scheme.{u}} [ConnectedSpace X] [IsLocallyNoetherian X]

omit [ConnectedSpace X] [IsLocallyNoetherian X] in
/-- 連結有限 étale 被覆への引き戻しは、
水平性と全連結有限 étale 被覆に対する境界条件 `(†)` を保つ。 -/
theorem isHorizontal_and_boundaryCondition_comapFiniteEtale
    (D : X.EffectiveCartierDivisor) (hhor : IsHorizontal D)
    (hD : ConnectedCoverBoundaryCondition D) (Y : FiniteEtale X) (_hY : ConnectedSpace Y.left) :
    IsHorizontal (D.comapFiniteEtale Y) ∧
      ConnectedCoverBoundaryCondition (D.comapFiniteEtale Y) := by
  obtain ⟨hregular, hcrossing, hgeneric⟩ := hD
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hbase : Y.hom ≫ specULiftZIsTerminal.from X = specULiftZIsTerminal.from Y.left :=
      specULiftZIsTerminal.comp_from Y.hom
    change (D.comapFiniteEtale Y).IsHorizontalOver (specULiftZIsTerminal.from Y.left)
    rw [← hbase]
    exact D.comap_components_denseRange_of_isHorizontalOver
      (specULiftZIsTerminal.from X) Y.hom hhor
  · exact Scheme.IdealSheafData.IsAmbientRegularAlongSupport.comap_of_etale
      D.val Y.hom hregular
  · exact D.exists_normalCrossingPointOfResidueCharacteristic_on_comapComponent
      Y.hom 2 hcrossing
  · intro Z hZ
    change HasGeometricallyIntegralGenericComponents
      ((D.val.comap Y.hom).comap Z.hom)
    rw [← D.val.comap_comp Z.hom Y.hom]
    exact hgeneric (FiniteEtale.mk (Z.hom ≫ Y.hom)) hZ

end EtaleFundamentalGroups.CartierBoundary
