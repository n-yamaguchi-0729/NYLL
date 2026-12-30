/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/
module

public import Nyll.GaloisCohomology.FieldTheory.ClosedUltrapower
public import Nyll.GaloisCohomology.FieldTheory.ConjugateSpaces
public import Nyll.GaloisCohomology.FieldTheory.EmbeddingOrbit
public import Nyll.GaloisCohomology.FieldTheory.FrobeniusGerms
public import Nyll.GaloisCohomology.FieldTheory.FrobeniusWeightCriterion
public import Nyll.GaloisCohomology.FieldTheory.GermIndependence
public import Nyll.GaloisCohomology.FieldTheory.PerfectionLevel
public import Nyll.GaloisCohomology.FieldTheory.QuadraticFixedTests
public import Nyll.GaloisCohomology.FieldTheory.QuadraticShifts
public import Nyll.GaloisCohomology.FieldTheory.RadicalGalois
public import Nyll.GaloisCohomology.FieldTheory.RestrictionQuotient
public import Nyll.GaloisCohomology.FieldTheory.FiniteAlgebraicConstants
public import Nyll.GaloisCohomology.FieldTheory.FiniteConstants
public import Nyll.GaloisCohomology.FieldTheory.FinitelyGeneratedCharZero
public import Nyll.GaloisCohomology.FieldTheory.FinitelyGeneratedModel
public import Nyll.GaloisCohomology.FieldTheory.FiniteTypeClosedResidue
public import Nyll.GaloisCohomology.FieldTheory.NormalArithmeticSubalgebra
public import Nyll.GaloisCohomology.FieldTheory.FinitelyGeneratedExtensions
public import Nyll.GaloisCohomology.FieldTheory.NumberFieldFiniteGeneration
public import Nyll.GaloisCohomology.FieldTheory.FinitelyGeneratedPositiveChar
public import Nyll.GaloisCohomology.FieldTheory.FinitelyGeneratedRoots
public import Nyll.GaloisCohomology.FieldTheory.IntegralClosureTorsion
public import Nyll.GaloisCohomology.FieldTheory.ScalarRatioRigidity

public import Nyll.GaloisCohomology.FieldTheory.FiniteCompositumDegree

public import Nyll.GaloisCohomology.FieldTheory.FiniteFrobeniusTower
public import Nyll.GaloisCohomology.FieldTheory.FiniteFrobeniusPeriodicField
public import Nyll.GaloisCohomology.FieldTheory.PeriodicHilbert90
public import Nyll.GaloisCohomology.FieldTheory.FiniteActionHilbert90
public import Nyll.GaloisCohomology.FieldTheory.FiniteFrobeniusUnits
public import Nyll.GaloisCohomology.FieldTheory.PeriodicSubfield
public import Nyll.GaloisCohomology.FieldTheory.PeriodicGalois

public import Nyll.GaloisCohomology.FieldTheory.PeriodicGaloisAction

public import Nyll.GaloisCohomology.FieldTheory.ConstantTensorEquiv
public import Nyll.GaloisCohomology.FieldTheory.CompositumNorm
public import Nyll.GaloisCohomology.FieldTheory.NormTraceNormalAmbient
public import Nyll.GaloisCohomology.FieldTheory.SimpleBaseChangeNorm
public import Nyll.GaloisCohomology.FieldTheory.CompositumCyclic


public import Nyll.GaloisCohomology.FieldTheory.CoefficientFrobenius
public import Nyll.GaloisCohomology.FieldTheory.FiniteFrobeniusFixed
public import Nyll.GaloisCohomology.FieldTheory.SimultaneousFrobeniusWeights
public import Nyll.GaloisCohomology.FieldTheory.SupportedTests
public import Nyll.GaloisCohomology.FieldTheory.WittCoefficientClasses
public import Nyll.GaloisCohomology.FieldTheory.WittCoefficientFrobenius
public import Nyll.GaloisCohomology.FieldTheory.AlgebraicConstantGeneration
public import Nyll.GaloisCohomology.FieldTheory.PerfectFinitelyGenerated
public import Nyll.GaloisCohomology.FieldTheory.FiniteConstantComposita
public import Nyll.GaloisCohomology.FieldTheory.AbFaithfulness.All
public import Nyll.GaloisCohomology.FieldTheory.PadicFiniteTypeRoots

/-!
# Field-theoretic inputs for Galois cohomology

Collects finite algebraic constants, finitely generated field models, roots,
and integral-closure torsion.
-/
