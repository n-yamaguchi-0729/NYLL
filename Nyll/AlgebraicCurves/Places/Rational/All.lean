module

/-
Copyright (c) 2026 Naganori Yamaguchi (local additions and compilation).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)

This library builds on Anthropic's Fermat's Last Theorem in Lean 4;
no direct Anthropic source-file match is established for this module.
Upstream NOTICE (Copyright 2026 Anthropic, PBC): https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/NOTICE
Upstream per-file ATTRIBUTION: https://github.com/anthropics/fermats-last-theorem/blob/aa2d8b34692b16c70f699536de0d8e75b9a3e9ef/ATTRIBUTION.md
Repository maintainer: Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
-/

public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Rational.Classification
public import Nyll.AlgebraicCurves.Places.Rational.Differentials
public import Nyll.AlgebraicCurves.Places.Rational.FiniteOrder
public import Nyll.AlgebraicCurves.Places.Rational.Infinity
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncRationalPlaceIntegralBase
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncSquareFibers
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncDegEqOneAlgClosed
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncDegNeZero
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncDegreeEqZeroEqOrd
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncDegreeEqZeroEqOrdAlgebraMap
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncDegreeEqZeroPrincipal
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncEllSubEllEqGenusZero
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncEqPlaceInftyIffNeOfHeightOneSpectrum
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncEvalAtPlaceInftyEq
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncEvalAtPlaceOfPointAlgebraMap
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncAlgEquivCongrRingEquivPlaceInftyEqPlaceOfPointZeroEq
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncAlgebraMapOrdEqZero
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncNeOfHeightOneSpectrum
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncFiniteDimensionalLSpaceZero
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncFiniteSetOfOrdNeZero
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncHasPrincipalDivisors
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncIndexOfSpecialtyFinite
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncPrincipalDegreeEqZero
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncMapDomainEqOrdDivMap
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncPlaceRatFuncTower
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncOrdXSubC
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncOrdPlaceInftyEqOrdPlaceInftyAddSumOrdPlaceOfPoint
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncStichtenothGenusExists
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncStichtenothGenusExistsRatFuncTower
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncSubsingletonSetOfNeOfHeightOneSpectrum
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncToValuationSubringEq
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncGlobalResidueFormula
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncTraceLocalResidueFinitePlaceDivPowEqZero
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncTraceLocalResiduePlaceInftyXPowEqZero
public import Nyll.AlgebraicCurves.Places.Rational.RatFuncWeilReciprocity
public import Nyll.AlgebraicCurves.Places.Rational.RationalCyclicBoundaryPlaces
public import Nyll.AlgebraicCurves.Places.Rational.QuadraticPolynomialInfinity
