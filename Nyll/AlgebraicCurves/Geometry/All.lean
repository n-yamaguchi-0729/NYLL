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

public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.All
public import Nyll.AlgebraicCurves.Geometry.Curves.All
public import Nyll.AlgebraicCurves.Geometry.Deformation.All
public import Nyll.AlgebraicCurves.Geometry.Descent.All
public import Nyll.AlgebraicCurves.Geometry.Picard.All
public import Nyll.AlgebraicCurves.Geometry.Projective.All
public import Nyll.AlgebraicCurves.Geometry.AlgHomEqRestrictAlongEq
public import Nyll.AlgebraicCurves.Geometry.NonzeroDifferential
public import Nyll.AlgebraicCurves.Geometry.BoundedTwoCochainLocalCoboundaries
public import Nyll.AlgebraicCurves.Geometry.CoboundaryAtInfinitySmallExtension
public import Nyll.AlgebraicCurves.Geometry.DiscSectionsLocalityHenselSections
public import Nyll.AlgebraicCurves.Geometry.InjectiveEllSubSumSingleEqZero
public import Nyll.AlgebraicCurves.Geometry.IntDegreeAddOneSubLeEll
public import Nyll.AlgebraicCurves.Geometry.IsRationalMemEvalAtEqAlgHom
public import Nyll.AlgebraicCurves.Geometry.LocalCoboundarySmallExtension
public import Nyll.AlgebraicCurves.Geometry.MulEqHochschildCoboundary
public import Nyll.AlgebraicCurves.Geometry.FundamentalIdentityAlong
public import Nyll.AlgebraicCurves.Geometry.InvSmulDEqZeroIffPowEq
public import Nyll.AlgebraicCurves.Geometry.IsClosedSingletonNeGenericPoint
public import Nyll.AlgebraicCurves.Geometry.MapNeZeroTame
public import Nyll.AlgebraicCurves.Geometry.MemMulEval2Mem
public import Nyll.AlgebraicCurves.Geometry.AlgEquivFunctionFieldIso
public import Nyll.AlgebraicCurves.Geometry.OneLeDeg
public import Nyll.AlgebraicCurves.Geometry.WeilReciprocity
public import Nyll.AlgebraicCurves.Geometry.WeilReciprocityAlgClosed
public import Nyll.AlgebraicCurves.Geometry.Schemes.All
public import Nyll.AlgebraicCurves.Geometry.Sheaves.All
