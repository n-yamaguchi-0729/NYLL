module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.EtaleFundamentalGroups.Cohomology.All
public import Nyll.EtaleFundamentalGroups.Completions.All
public import Nyll.EtaleFundamentalGroups.ContinuousActions.All
public import Nyll.EtaleFundamentalGroups.FiniteEtale.All
public import Nyll.EtaleFundamentalGroups.GaloisCategories.All
public import Nyll.EtaleFundamentalGroups.GaloisCovers.All
public import Nyll.EtaleFundamentalGroups.GenericTensor.All
public import Nyll.EtaleFundamentalGroups.GeometricFiber.All
public import Nyll.EtaleFundamentalGroups.Inertia.All
public import Nyll.EtaleFundamentalGroups.Kummer.All
public import Nyll.EtaleFundamentalGroups.LocalGeometry.All
public import Nyll.EtaleFundamentalGroups.Normalization.All
public import Nyll.EtaleFundamentalGroups.Purity.All
public import Nyll.EtaleFundamentalGroups.Purity.CharacterPurity
public import Nyll.EtaleFundamentalGroups.Ramification.All
public import Nyll.EtaleFundamentalGroups.StrictHenselian.All
public import Nyll.EtaleFundamentalGroups.Tame.All

public import Nyll.SchemeTheory.FiniteEtale.Forget.FiniteCoequalizers
public import Nyll.EtaleFundamentalGroups.Frobenius.All
public import Nyll.EtaleFundamentalGroups.Arithmetic.DeckPoint
public import Nyll.EtaleFundamentalGroups.Arithmetic.TwistCharacter
public import Nyll.EtaleFundamentalGroups.CoveringData.InertiaRoots
public import Nyll.EtaleFundamentalGroups.CoveringData.LabelDescent
public import Nyll.EtaleFundamentalGroups.CoveringData.PointAssignment
public import Nyll.EtaleFundamentalGroups.CoveringData.PrimaryGluing
public import Nyll.EtaleFundamentalGroups.CoveringData.Projective
public import Nyll.EtaleFundamentalGroups.CoveringData.RuleFrobenius
public import Nyll.EtaleFundamentalGroups.CoveringData.TameBound
public import Nyll.EtaleFundamentalGroups.Frobenius.CyclicTest
public import Nyll.EtaleFundamentalGroups.Frobenius.Cyclotomic
public import Nyll.EtaleFundamentalGroups.Frobenius.IdealLift
public import Nyll.EtaleFundamentalGroups.Frobenius.MarkedOpen
public import Nyll.EtaleFundamentalGroups.Frobenius.PullbackKernel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianOpenImage
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BoundedFibreLifts
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointAutomorphism
public import Nyll.EtaleFundamentalGroups.GeometricFiber.RealSplitMap
public import Nyll.EtaleFundamentalGroups.GeometricFiber.SeparableSourceMap
public import Nyll.EtaleFundamentalGroups.Inertia.BoundaryRadical
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.DeckSpecialization
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.HorizontalKernel
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.PrimeDescent
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.SplitHorizontal
public import Nyll.EtaleFundamentalGroups.Inertia.PartialPlaceRestriction
public import Nyll.EtaleFundamentalGroups.Normalization.OpenRamification
public import Nyll.EtaleFundamentalGroups.Tame.Exponent
public import Nyll.EtaleFundamentalGroups.GaloisCovers.AffineComponentFields
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FieldSourceEmbedding
public import Nyll.EtaleFundamentalGroups.Inertia.AbelianInertiaRoot
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.AbelianInertia
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.PrimeInertia

/-!
# Étale fundamental groups

Finite étale covers and the étale fundamental group, with Galois categories, ramification,
inertia, purity and specialization. Includes Kummer covers and comparison constructions.
-/
