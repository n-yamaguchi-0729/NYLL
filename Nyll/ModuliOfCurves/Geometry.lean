/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Belyi.Projective
public import Nyll.ModuliOfCurves.Comparison.Completion
public import Nyll.ModuliOfCurves.Comparison.Density.TestQuotient
public import Nyll.ModuliOfCurves.Comparison.GeometricComparison
public import Nyll.ModuliOfCurves.Comparison.PointedModels
public import Nyll.ModuliOfCurves.Covers.ClassifyingArithmetic
public import Nyll.ModuliOfCurves.Covers.ConnectedAtlas
public import Nyll.ModuliOfCurves.Covers.Paths
public import Nyll.ModuliOfCurves.Covers.Representable
public import Nyll.ModuliOfCurves.GenusZero.ChartPoints
public import Nyll.ModuliOfCurves.GenusZero.FourPointGroup
public import Nyll.ModuliOfCurves.MappingClass.Existence
public import Nyll.ModuliOfCurves.MappingClass.Forget
public import Nyll.ModuliOfCurves.Spaces.Separation
public import Nyll.ModuliOfCurves.Stacks.DeligneMumford
public import Nyll.ModuliOfCurves.Stacks.FundamentalGroup
public import Nyll.ModuliOfCurves.Stacks.Punctured

/-!
# Geometric stabilizers and monodromy of pointed curves

This entry point extends the earlier cartesian cover and configuration
library with algebraicity, the Deligne–Mumford property in the stable
range, infinitesimal stabilizers, the conformal path groupoid,
the comparison morphism from completed Betti loops, and the faithful
outer action on the three-punctured projective line.
-/
