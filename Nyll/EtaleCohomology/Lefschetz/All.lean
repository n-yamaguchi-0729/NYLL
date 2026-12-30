module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleCohomology.Lefschetz.AmpleClass
public import Nyll.EtaleCohomology.Lefschetz.AmpleDivisor
public import Nyll.EtaleCohomology.Lefschetz.ArithmeticPencil
public import Nyll.EtaleCohomology.Lefschetz.Axis
public import Nyll.EtaleCohomology.Lefschetz.BoundaryDuality
public import Nyll.EtaleCohomology.Lefschetz.BoundaryTests
public import Nyll.EtaleCohomology.Lefschetz.BoundaryWeights
public import Nyll.EtaleCohomology.Lefschetz.ClosedPurity
public import Nyll.EtaleCohomology.Lefschetz.ComponentRoots
public import Nyll.EtaleCohomology.Lefschetz.Components
public import Nyll.EtaleCohomology.Lefschetz.Curve
public import Nyll.EtaleCohomology.Lefschetz.CurveDegree
public import Nyll.EtaleCohomology.Lefschetz.CurveMonodromy
public import Nyll.EtaleCohomology.Lefschetz.DisjointCover
public import Nyll.EtaleCohomology.Lefschetz.DivisorTrace
public import Nyll.EtaleCohomology.Lefschetz.Extreme
public import Nyll.EtaleCohomology.Lefschetz.FamilyInvariants
public import Nyll.EtaleCohomology.Lefschetz.FamilyPairing
public import Nyll.EtaleCohomology.Lefschetz.FibreComparison
public import Nyll.EtaleCohomology.Lefschetz.FibrePurity
public import Nyll.EtaleCohomology.Lefschetz.FiniteFieldDescent
public import Nyll.EtaleCohomology.Lefschetz.FinitePencil
public import Nyll.EtaleCohomology.Lefschetz.FixedCoinvariants
public import Nyll.EtaleCohomology.Lefschetz.FixedFunctionals
public import Nyll.EtaleCohomology.Lefschetz.FrobeniusTrace
public import Nyll.EtaleCohomology.Lefschetz.GeometricPencil
public import Nyll.EtaleCohomology.Lefschetz.Graded
public import Nyll.EtaleCohomology.Lefschetz.GysinKernel
public import Nyll.EtaleCohomology.Lefschetz.HardLefschetz
public import Nyll.EtaleCohomology.Lefschetz.HyperplaneInduction
public import Nyll.EtaleCohomology.Lefschetz.InvariantCup
public import Nyll.EtaleCohomology.Lefschetz.InvariantEdge
public import Nyll.EtaleCohomology.Lefschetz.InvariantSplitting
public import Nyll.EtaleCohomology.Lefschetz.JointPullback
public import Nyll.EtaleCohomology.Lefschetz.LocalizedInvariants
public import Nyll.EtaleCohomology.Lefschetz.ModelFrobenius
public import Nyll.EtaleCohomology.Lefschetz.ModelPairing
public import Nyll.EtaleCohomology.Lefschetz.ModelWeights
public import Nyll.EtaleCohomology.Lefschetz.MonodromyRange
public import Nyll.EtaleCohomology.Lefschetz.OuterDegrees
public import Nyll.EtaleCohomology.Lefschetz.PencilBoundary
public import Nyll.EtaleCohomology.Lefschetz.PencilCut
public import Nyll.EtaleCohomology.Lefschetz.PencilGraph
public import Nyll.EtaleCohomology.Lefschetz.PencilObstruction
public import Nyll.EtaleCohomology.Lefschetz.PencilPairing
public import Nyll.EtaleCohomology.Lefschetz.PencilRestriction
public import Nyll.EtaleCohomology.Lefschetz.PencilWeights
public import Nyll.EtaleCohomology.Lefschetz.ProperComponents
public import Nyll.EtaleCohomology.Lefschetz.PureMonodromy
public import Nyll.EtaleCohomology.Lefschetz.SmoothDivisor
public import Nyll.EtaleCohomology.Lefschetz.SmoothHyperplane
public import Nyll.EtaleCohomology.Lefschetz.TensorPower
public import Nyll.EtaleCohomology.Lefschetz.TopDegree
public import Nyll.EtaleCohomology.Lefschetz.TopRestriction
public import Nyll.EtaleCohomology.Lefschetz.TraceFactorization
public import Nyll.EtaleCohomology.Lefschetz.UpperVanishing
public import Nyll.EtaleCohomology.Lefschetz.Weak
public import Nyll.EtaleCohomology.Lefschetz.WeakCoefficients
public import Nyll.EtaleCohomology.Lefschetz.WeakComplement

/-!
# Weak and Hard Lefschetz for étale cohomology

The main results are `EtaleCohomology.hardLefschetz` for exponents at most
the dimension and `EtaleCohomology.hardLefschetz_all` for all nonnegative
exponents, with the source in integer degree.
-/
