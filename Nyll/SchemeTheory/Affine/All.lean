/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Affine.OpenNeighborhoods
public import Nyll.SchemeTheory.Affine.AffineFppfComparison
public import Nyll.SchemeTheory.Affine.AffineFppfComparisonUnit
public import Nyll.SchemeTheory.Affine.AffinizationDescent
public import Nyll.SchemeTheory.Affine.ChartStalkLocalization
public import Nyll.SchemeTheory.Affine.ClosedBaseChangeSections
public import Nyll.SchemeTheory.Affine.CoefficientPullbackSquare
public import Nyll.SchemeTheory.Affine.ConnectedOfGlobalSections
public import Nyll.SchemeTheory.Affine.FaithfullyFlatSectionSurjectivity
public import Nyll.SchemeTheory.Affine.FiniteSchemeAlgebra
public import Nyll.SchemeTheory.Affine.FiniteSchemeAlgebraBaseChange
public import Nyll.SchemeTheory.Affine.FiniteSchemeScalarFunctor
public import Nyll.SchemeTheory.Affine.FiniteSchemeScalarNaturality
public import Nyll.SchemeTheory.Affine.FiniteSchemeScalarQuotient
public import Nyll.SchemeTheory.Affine.FiniteSchemeUnitRestriction
public import Nyll.SchemeTheory.Affine.FiniteSchemeUnitRestrictionGeometry
public import Nyll.SchemeTheory.Affine.FlatBaseChangeAffinization
public import Nyll.SchemeTheory.Affine.FlatBaseChangeSections
public import Nyll.SchemeTheory.Affine.GeometricPointLocalization
public import Nyll.SchemeTheory.Affine.GeometricallyConnectedOfGlobalSections
public import Nyll.SchemeTheory.Affine.HomGlobalSections
public import Nyll.SchemeTheory.Affine.OverSpectrum
public import Nyll.SchemeTheory.Affine.PrimePairHartogs
public import Nyll.SchemeTheory.Affine.ProjBasicOpen
public import Nyll.SchemeTheory.Affine.RegularPairHartogs
public import Nyll.SchemeTheory.Affine.RegularSection
public import Nyll.SchemeTheory.Affine.RelativeSectionsOnSpectra
public import Nyll.SchemeTheory.Affine.SectionsBaseChange
public import Nyll.SchemeTheory.Affine.SectionsOnAffineOpens
public import Nyll.SchemeTheory.Affine.ClosedImmersionBaseChangeSections
public import Nyll.SchemeTheory.Affine.SeparatedIntersections
public import Nyll.SchemeTheory.Affine.SpecBaseChangeSectionsMap
public import Nyll.SchemeTheory.Affine.SpecFlatBaseChangeSections
public import Nyll.SchemeTheory.Affine.SpecSectionMap
public import Nyll.SchemeTheory.Affine.StalkBaseChange
public import Nyll.SchemeTheory.Affine.StalkBaseChangeSections
public import Nyll.SchemeTheory.Affine.StalkFractionField
public import Nyll.SchemeTheory.Affine.StalkLocalization
public import Nyll.SchemeTheory.Affine.UnramifiedGenericFiber
public import Nyll.SchemeTheory.Affine.WeilRestriction.All
public import Nyll.SchemeTheory.Affine.TensorSections

/- Canonical aggregate for SchemeTheory.Affine. -/

/-!
# Affine scheme infrastructure

This facade collects affine scheme infrastructure, including the equivalence
between affine schemes over a spectrum and their section algebras.
-/
