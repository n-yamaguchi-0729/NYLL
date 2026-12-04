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

public import Nyll.AlgebraicCurves.Geometry.Picard.AbelJacobi.All
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.All
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicPointsEquivariance
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicallyClosedPointHom
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.All
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.All
public import Nyll.AlgebraicCurves.Geometry.Picard.CompEqOpenImmersion
public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.All
public import Nyll.AlgebraicCurves.Geometry.Picard.Divisors.All
public import Nyll.AlgebraicCurves.Geometry.Picard.FiniteField.All
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.All
public import Nyll.AlgebraicCurves.Geometry.Picard.GroupLaw.All
public import Nyll.AlgebraicCurves.Geometry.Picard.IsClosedSetOfFibreModuleIsoUnit
public import Nyll.AlgebraicCurves.Geometry.Picard.IsFiniteToBaseGeometricFibreGenusEqZero
public import Nyll.AlgebraicCurves.Geometry.Picard.IsProperGeometricallyConnected
public import Nyll.AlgebraicCurves.Geometry.Picard.LFPFgIsoPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Poincare.All
public import Nyll.AlgebraicCurves.Geometry.Picard.PullbackSectionIdealPowModuleIso
public import Nyll.AlgebraicCurves.Geometry.Picard.PushforwardPullbackIso
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.All
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.All
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.All
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.All
public import Nyll.AlgebraicCurves.Geometry.Picard.CurveModelAlgebraicPoints
public import Nyll.AlgebraicCurves.Geometry.Picard.DivisionPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.DivisionPullbackCocycle
