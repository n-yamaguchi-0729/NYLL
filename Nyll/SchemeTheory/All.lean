/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.All
public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.MarkedCurveLift
public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.OpenCurveFamily
public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.PencilCover
public import Nyll.SchemeTheory.ProjectiveSpace.Pencils.PointedCurveRestriction
public import Nyll.SchemeTheory.Modules.All
public import Nyll.SchemeTheory.Affine.All
public import Nyll.SchemeTheory.CategoryTheory.All
public import Nyll.SchemeTheory.Compat.All
public import Nyll.SchemeTheory.Descent.All
public import Nyll.SchemeTheory.Divisors.All
public import Nyll.SchemeTheory.Etale.All
public import Nyll.SchemeTheory.Fibers.All
public import Nyll.SchemeTheory.FiniteEtale.All
public import Nyll.SchemeTheory.FiniteEtale.SmoothFiniteComplement
public import Nyll.SchemeTheory.FunctionFields.All
public import Nyll.SchemeTheory.LocalGeometry.All
public import Nyll.SchemeTheory.Morphisms.All
public import Nyll.SchemeTheory.Morphisms.FiniteEtaleCurveComponent
public import Nyll.SchemeTheory.NoetherNormalization.All
public import Nyll.SchemeTheory.Normalization.All
public import Nyll.SchemeTheory.PlaneCurves.All
public import Nyll.SchemeTheory.RingTheory.All
public import Nyll.SchemeTheory.Topology.All
public import Nyll.SchemeTheory.WeilRestriction.All
public import Nyll.SchemeTheory.AbhyankarLemma.All

public import Nyll.SchemeTheory.Sheaves.All
public import Nyll.SchemeTheory.Gluing.All
public import Nyll.SchemeTheory.Cohomology.All
public import Nyll.SchemeTheory.HomologicalAlgebra.All

/-
# Scheme theory

Reader-facing entry point for the scheme-theoretic and commutative-algebra
modules in this workspace.
-/
public import Nyll.SchemeTheory.GroupSchemes.All
public import Nyll.SchemeTheory.BaseChange.BaseChangedIdentifiedModelIso
public import Nyll.SchemeTheory.BaseChange.All


public import Nyll.SchemeTheory.AlgebraicPoints.All
public import Nyll.SchemeTheory.Cycles.Zero.All
public import Nyll.SchemeTheory.Cycles.Zero.ChangeBase
public import Nyll.SchemeTheory.Cycles.Zero.DedekindOrder
public import Nyll.SchemeTheory.Cycles.Zero.IntegerGeneration
public import Nyll.SchemeTheory.Cycles.Zero.IntegerNorm
public import Nyll.SchemeTheory.Cycles.Zero.IntegerReduction
public import Nyll.SchemeTheory.Cycles.Zero.IntegerRestriction
public import Nyll.SchemeTheory.Descent.RegularTwist
public import Nyll.SchemeTheory.Descent.SmoothTwist
public import Nyll.SchemeTheory.Descent.StableAffine
public import Nyll.SchemeTheory.Divisors.PrincipalNeighbourhood
public import Nyll.SchemeTheory.Etale.UnramifiedOpen
public import Nyll.SchemeTheory.FiniteEtale.UniformBoundedCover
public import Nyll.SchemeTheory.LocalGeometry.ImmediateSpecialization
public import Nyll.SchemeTheory.Morphisms.ArithmeticFixedPoint
public import Nyll.SchemeTheory.Morphisms.ArithmeticInversion
public import Nyll.SchemeTheory.Morphisms.ArithmeticResidueRoots
public import Nyll.SchemeTheory.Morphisms.ArithmeticSplitBoundary
public import Nyll.SchemeTheory.Morphisms.ConstantCurveExtension
public import Nyll.SchemeTheory.Morphisms.EtaleSectionRoot
public import Nyll.SchemeTheory.Morphisms.GeometricFibreDescent
public import Nyll.SchemeTheory.Morphisms.IntegerRegular
public import Nyll.SchemeTheory.Morphisms.IntegralBoundary
public import Nyll.SchemeTheory.Morphisms.OpenCurveReduction
public import Nyll.SchemeTheory.Morphisms.OrderModel
public import Nyll.SchemeTheory.Morphisms.RealAlgebraicPoint
public import Nyll.SchemeTheory.Morphisms.RegularPointedFamily
public import Nyll.SchemeTheory.Morphisms.RelativeCurveCompletion
public import Nyll.SchemeTheory.Morphisms.RelativeOpenReduction
public import Nyll.SchemeTheory.Morphisms.ResidueFibre
public import Nyll.SchemeTheory.Morphisms.ResidueRoots
public import Nyll.SchemeTheory.Morphisms.SmoothInCodimensionOne
public import Nyll.SchemeTheory.Morphisms.SmoothOpenModel
public import Nyll.SchemeTheory.Morphisms.SmoothProjectiveChart
public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.IncidentOpen
public import Nyll.SchemeTheory.RingTheory.AlgebraicallyClosedLift
public import Nyll.SchemeTheory.RingTheory.CurveCovers.BoundedQuotients
public import Nyll.SchemeTheory.RingTheory.Etale.KummerFrobenius
public import Nyll.SchemeTheory.RingTheory.SimultaneousParameters
public import Nyll.SchemeTheory.RingTheory.QuarticSurface.Branches
public import Nyll.SchemeTheory.RingTheory.QuarticSurface.Normal
public import Nyll.SchemeTheory.Morphisms.BirationalSource
public import Nyll.SchemeTheory.Morphisms.SmoothCurveBase
public import Nyll.SchemeTheory.Nisnevich.MilnorUnits
public import Nyll.SchemeTheory.Nisnevich.Relative
public import Nyll.SchemeTheory.Nisnevich.FieldDirectImage
public import Nyll.SchemeTheory.Nisnevich.SectionExactness
public import Nyll.SchemeTheory.Nisnevich.Excision
public import Nyll.SchemeTheory.Nisnevich.GenericLift
public import Nyll.SchemeTheory.Nisnevich.Gluing
public import Nyll.SchemeTheory.Nisnevich.DisjointSupports
public import Nyll.SchemeTheory.Nisnevich.OpenSupports
public import Nyll.SchemeTheory.RingTheory.GeometricPointFactors
public import Nyll.SchemeTheory.Nisnevich.ConiveauCoefficients
public import Nyll.SchemeTheory.Nisnevich.MilnorCongruencePresentation
public import Nyll.SchemeTheory.Nisnevich.MilnorTameExact
public import Nyll.SchemeTheory.Nisnevich.MilnorTameLow
public import Nyll.SchemeTheory.Nisnevich.MilnorTameNaturality
public import Nyll.SchemeTheory.Nisnevich.HenselianConiveau
public import Nyll.SchemeTheory.Nisnevich.MilnorGenericTest
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportPointResidue
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceCycle
public import Nyll.SchemeTheory.Nisnevich.DivisorResidue
public import Nyll.SchemeTheory.Nisnevich.MilnorCurveMoving
public import Nyll.SchemeTheory.Nisnevich.MilnorPrincipalUnits
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportConductorComparison
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportHenselianCurve
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportVanishing
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceEtaleFlag
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceExtension
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceLocal
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceStalk
public import Nyll.SchemeTheory.Nisnevich.PunctureProjection
public import Nyll.SchemeTheory.Nisnevich.FiniteSectionProjection
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportBranchProduct
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportBranchesComparison
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportComponentBranch
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCurveBranches
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCurveSymbol
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportNormalizationBranches
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportOpenNormalization
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportPointOrder
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceLocalChange
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceLocalMoving
public import Nyll.SchemeTheory.Nisnevich.PunctureCurveOrder
public import Nyll.SchemeTheory.Nisnevich.PuncturePairPull
public import Nyll.SchemeTheory.Nisnevich.PunctureRelativeBoundary
public import Nyll.SchemeTheory.Nisnevich.CurvePrincipalChow
public import Nyll.SchemeTheory.Nisnevich.MilnorBranchNorm
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportComponentApproximation
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCurveImageNorm
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCurvePrincipal
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportNormalizationIso
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceChart
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceReciprocityDescent
public import Nyll.SchemeTheory.Nisnevich.PunctureChartFiber
public import Nyll.SchemeTheory.Nisnevich.PunctureCurveMoving
public import Nyll.SchemeTheory.Nisnevich.MilnorBranchFiberEquiv
public import Nyll.SchemeTheory.Nisnevich.MilnorBranchSymbol
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportFiniteCurve
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceNormalFiniteChart
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePostcompose
public import Nyll.SchemeTheory.Nisnevich.PunctureLocalEvaluation
public import Nyll.SchemeTheory.Nisnevich.LocalConiveauLowerComplete
public import Nyll.SchemeTheory.Nisnevich.LocalConiveauOrder
public import Nyll.SchemeTheory.Nisnevich.LocalConiveauSectionRange
public import Nyll.SchemeTheory.Nisnevich.MilnorBlowupBranches
public import Nyll.SchemeTheory.Nisnevich.MilnorBlowupRegular
public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenCurveMap
public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenFinite
public import Nyll.SchemeTheory.Nisnevich.MilnorMovingSupport
public import Nyll.SchemeTheory.Nisnevich.MilnorTransferQuotient
public import Nyll.SchemeTheory.Nisnevich.MilnorTransferUnit
public import Nyll.SchemeTheory.Nisnevich.PunctureWeightedZero
public import Nyll.SchemeTheory.Nisnevich.LocalConiveauRegularThree
public import Nyll.SchemeTheory.Nisnevich.MilnorBlowupMatching
public import Nyll.SchemeTheory.Nisnevich.MilnorMovingRegular
public import Nyll.SchemeTheory.Nisnevich.MilnorTransferBaseNormal
public import Nyll.SchemeTheory.Nisnevich.MilnorTransferBranch
public import Nyll.SchemeTheory.RingTheory.PointedDVR
public import Nyll.SchemeTheory.RingTheory.RadicalLocalization

/-!
# Scheme theory

Foundations for algebraic geometry: schemes and morphisms, descent, normalization, finite étale
covers, sheaves and cohomology. Includes commutative algebra and Abhyankar's lemma.
-/
