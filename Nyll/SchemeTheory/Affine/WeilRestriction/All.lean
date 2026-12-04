/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Affine.WeilRestriction.Basic
public import Nyll.SchemeTheory.Affine.WeilRestriction.FiniteEtale
public import Nyll.SchemeTheory.Affine.WeilRestriction.Global
public import Nyll.SchemeTheory.Affine.WeilRestriction.GlobalBaseChange
public import Nyll.SchemeTheory.Affine.WeilRestriction.GlobalFiniteEtale
public import Nyll.SchemeTheory.Affine.WeilRestriction.Glued
public import Nyll.SchemeTheory.Affine.WeilRestriction.GluedRepresentable
public import Nyll.SchemeTheory.Affine.WeilRestriction.InternalHom
public import Nyll.SchemeTheory.Affine.WeilRestriction.Local
public import Nyll.SchemeTheory.Affine.WeilRestriction.LocalCover
public import Nyll.SchemeTheory.Affine.WeilRestriction.LocalRestriction
public import Nyll.SchemeTheory.Affine.WeilRestriction.ProjectiveUnitOpen
public import Nyll.SchemeTheory.Affine.WeilRestriction.ProjectiveUnitCharts
public import Nyll.SchemeTheory.Affine.WeilRestriction.ProjectiveUnitCover
public import Nyll.SchemeTheory.Affine.WeilRestriction.UnitNormPolynomial
public import Nyll.SchemeTheory.Affine.WeilRestriction.Units
public import Nyll.SchemeTheory.Affine.WeilRestriction.UnitsOnSchemes
public import Nyll.SchemeTheory.Affine.WeilRestriction.ProjectiveUnitOrbits
public import Nyll.SchemeTheory.Affine.WeilRestriction.UnitGroupScheme
public import Nyll.SchemeTheory.Affine.WeilRestriction.ScalarQuotientPresheaf
public import Nyll.SchemeTheory.Affine.WeilRestriction.ScalarQuotientSchemePresheaf
public import Nyll.SchemeTheory.Affine.WeilRestriction.ScalarQuotientLocalBijection
public import Nyll.SchemeTheory.Affine.WeilRestriction.ProjectiveUnitDimension
public import Nyll.SchemeTheory.Affine.WeilRestriction.ScalarQuotientGroupScheme
public import Nyll.SchemeTheory.Affine.WeilRestriction.ProjectiveUnitGeometric
public import Nyll.SchemeTheory.Affine.WeilRestriction.ScalarQuotientBaseChange
public import Nyll.SchemeTheory.Affine.WeilRestriction.UnitRestriction
public import Nyll.SchemeTheory.Affine.WeilRestriction.UnitRestrictionGeometry
public import Nyll.SchemeTheory.Affine.WeilRestriction.UnitRestrictionSplitting
public import Nyll.SchemeTheory.Affine.WeilRestriction.UnitRestrictionSurjective
public import Nyll.SchemeTheory.Affine.WeilRestriction.UnitRestrictionFibers
public import Nyll.SchemeTheory.Affine.WeilRestriction.ScalarQuotientRestriction
public import Nyll.SchemeTheory.Affine.WeilRestriction.ScalarQuotientRestrictionSheaf
public import Nyll.SchemeTheory.Affine.WeilRestriction.UnitNormSchemeRepresentation
public import Nyll.SchemeTheory.Affine.WeilRestriction.ScalarQuotientRestrictionScheme
public import Nyll.SchemeTheory.Affine.WeilRestriction.ScalarQuotientRestrictionGeometry
public import Nyll.SchemeTheory.Affine.WeilRestriction.ScalarQuotientRestrictionGroup
public import Nyll.SchemeTheory.Affine.WeilRestriction.SplitScalarQuotient
public import Nyll.SchemeTheory.Affine.WeilRestriction.SplitScalarQuotientTorus
public import Nyll.SchemeTheory.Affine.WeilRestriction.ScalarQuotientZariski
public import Nyll.SchemeTheory.Affine.WeilRestriction.ScalarQuotientFieldPoints
public import Nyll.SchemeTheory.Affine.WeilRestriction.NilpotentUnitCoordinates
public import Nyll.SchemeTheory.Affine.WeilRestriction.NilpotentUnitScheme
public import Nyll.SchemeTheory.Affine.WeilRestriction.NilpotentUnitKernelSquare
public import Nyll.SchemeTheory.Affine.WeilRestriction.NilpotentIdealBasis
public import Nyll.SchemeTheory.Affine.WeilRestriction.NilpotentIdealGroup
public import Nyll.SchemeTheory.Affine.WeilRestriction.NilpotentUnitLogCoordinates
public import Nyll.SchemeTheory.Affine.WeilRestriction.NilpotentUnitLogarithm
public import Nyll.SchemeTheory.Affine.WeilRestriction.SquareZeroUnitGroup

/-! Canonical aggregate for SchemeTheory.Affine.WeilRestriction. -/
