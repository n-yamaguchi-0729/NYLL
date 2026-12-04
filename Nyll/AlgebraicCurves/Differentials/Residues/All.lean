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

public import Nyll.AlgebraicCurves.Differentials.Residues.Basic
public import Nyll.AlgebraicCurves.Differentials.Residues.Canonical
public import Nyll.AlgebraicCurves.Differentials.Residues.Construction
public import Nyll.AlgebraicCurves.Differentials.Residues.UniqueHasSimpleResidue
public import Nyll.AlgebraicCurves.Differentials.Residues.LinearMapHasSimpleResidueKerEqRegularRangeEqSumZeroFinrankCorner
public import Nyll.AlgebraicCurves.Differentials.Residues.MemPolarDifferentialsHasSimpleResidue
public import Nyll.AlgebraicCurves.Differentials.Residues.PlaceResidueEqAlgebraMap
public import Nyll.AlgebraicCurves.Differentials.Residues.PlaceRingHomResidueEqIsPrimeLe
public import Nyll.AlgebraicCurves.Differentials.Residues.FibreIdentity
public import Nyll.AlgebraicCurves.Differentials.Residues.FibreResidueIdentityAlong
public import Nyll.AlgebraicCurves.Differentials.Residues.HasCanonicalLocalResidueK
public import Nyll.AlgebraicCurves.Differentials.Residues.KaehlerResidueTermDiagonalHomEqZero
public import Nyll.AlgebraicCurves.Differentials.Residues.RationalSimplePoles
public import Nyll.AlgebraicCurves.Differentials.Residues.ResidueTheoremKAlgClosed
public import Nyll.AlgebraicCurves.Differentials.Residues.ResidueTheoremKRatFunc
public import Nyll.AlgebraicCurves.Differentials.Residues.ResidueTheoremFunctionField
public import Nyll.AlgebraicCurves.Differentials.Residues.ResidueTheoremAlgClosed
public import Nyll.AlgebraicCurves.Differentials.Residues.ResidueTheoremPerfectField
public import Nyll.AlgebraicCurves.Differentials.Residues.ResidueTheoremResidueTheoremK
public import Nyll.AlgebraicCurves.Differentials.Residues.ResidueTheoremResidueTheoremRatFunc
public import Nyll.AlgebraicCurves.Differentials.Residues.ResidueTheoremRatFuncPerfectField
public import Nyll.AlgebraicCurves.Differentials.Residues.ResidueTraceCompletionCommute
public import Nyll.AlgebraicCurves.Differentials.Residues.ResidueNormEqNormResidue
public import Nyll.AlgebraicCurves.Differentials.Residues.SumEqZeroHasSimpleResidue
public import Nyll.AlgebraicCurves.Differentials.Residues.ResidueTraceProjection
public import Nyll.AlgebraicCurves.Differentials.Residues.TateAgreement
public import Nyll.AlgebraicCurves.Differentials.Residues.TateChainRule
public import Nyll.AlgebraicCurves.Differentials.Residues.TateCommFinite
public import Nyll.AlgebraicCurves.Differentials.Residues.TateTrace
public import Nyll.AlgebraicCurves.Differentials.Residues.TateTraceCompatSeparable
public import Nyll.AlgebraicCurves.Differentials.Residues.WeilKaehlerAgreeResidueTheorem
