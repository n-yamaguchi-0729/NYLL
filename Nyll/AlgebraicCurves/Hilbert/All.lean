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

public import Nyll.AlgebraicCurves.Hilbert.Functor.All
public import Nyll.AlgebraicCurves.Hilbert.PointIEqSpanFinrankPieceSuccLe
public import Nyll.AlgebraicCurves.Hilbert.PointFlatCompIdealBasicOpenEqSpan
public import Nyll.AlgebraicCurves.Hilbert.CoverFinrankPieceEqClosedImmersionFlatNoetherian
public import Nyll.AlgebraicCurves.Hilbert.CoverFinrankPieceEqClosedImmersionFlatFinitePresentation
public import Nyll.AlgebraicCurves.Hilbert.FinrankPieceEqEvalClosedImmersion
public import Nyll.AlgebraicCurves.Hilbert.FibreH0RankTensorPowEqHilbertFunctionOf
public import Nyll.AlgebraicCurves.Hilbert.IdealMemIffAppAwayToSectionEqZeroPolynomial
public import Nyll.AlgebraicCurves.Hilbert.IdealProjectivePieceSuccIff
public import Nyll.AlgebraicCurves.Hilbert.ClosedImmersionFinitePresentationFactorsIffMem
public import Nyll.AlgebraicCurves.Hilbert.LinearEquivBaseChangePieceMap
public import Nyll.AlgebraicCurves.Hilbert.SmallFieldModel
public import Nyll.AlgebraicCurves.Hilbert.PointIEqMap
public import Nyll.AlgebraicCurves.Hilbert.PointIEqSpanSurjective
public import Nyll.AlgebraicCurves.Hilbert.PointMemIffClosedImmersion
public import Nyll.AlgebraicCurves.Hilbert.PointHilbertFunctionOfMemIff
public import Nyll.AlgebraicCurves.Hilbert.UniformCoverGeomFibreIdealEqPoint
public import Nyll.AlgebraicCurves.Hilbert.FreePieceLocalRing
public import Nyll.AlgebraicCurves.Hilbert.MapMemIffTmulMkQPieceEqZero
public import Nyll.AlgebraicCurves.Hilbert.MemXPowMulMem
public import Nyll.AlgebraicCurves.Hilbert.SymmetricPowerData
