/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.AbutmentFiltration
public import Nyll.EtaleHomotopy.Site.BaseChange
public import Nyll.EtaleHomotopy.Site.Category
public import Nyll.EtaleHomotopy.Site.ChainRepresentability
public import Nyll.EtaleHomotopy.Site.Cohomology
public import Nyll.EtaleHomotopy.Site.ComponentColimits
public import Nyll.EtaleHomotopy.Site.ComponentMono
public import Nyll.EtaleHomotopy.Site.Convergence
public import Nyll.EtaleHomotopy.Site.ConvergenceMap
public import Nyll.EtaleHomotopy.Site.CoupleHom
public import Nyll.EtaleHomotopy.Site.CouplePage
public import Nyll.EtaleHomotopy.Site.CoupleSpectralSequence
public import Nyll.EtaleHomotopy.Site.DerivedComparison
public import Nyll.EtaleHomotopy.Site.DerivedConnecting
public import Nyll.EtaleHomotopy.Site.DerivedCouple
public import Nyll.EtaleHomotopy.Site.DerivedEdge
public import Nyll.EtaleHomotopy.Site.DerivedGlobalSections
public import Nyll.EtaleHomotopy.Site.DerivedHom
public import Nyll.EtaleHomotopy.Site.DerivedInternal
public import Nyll.EtaleHomotopy.Site.DerivedSections
public import Nyll.EtaleHomotopy.Site.DimensionShift
public import Nyll.EtaleHomotopy.Site.EtaleFirstPagePullback
public import Nyll.EtaleHomotopy.Site.EtaleGradedComposition
public import Nyll.EtaleHomotopy.Site.EtalePullback
public import Nyll.EtaleHomotopy.Site.EtalePullbackComposition
public import Nyll.EtaleHomotopy.Site.EtaleSpectralSequence
public import Nyll.EtaleHomotopy.Site.EtaleSpectralSequenceFunctor
public import Nyll.EtaleHomotopy.Site.ExactCouple
public import Nyll.EtaleHomotopy.Site.ExactTower
public import Nyll.EtaleHomotopy.Site.ExtComparison
public import Nyll.EtaleHomotopy.Site.ExtConvergence
public import Nyll.EtaleHomotopy.Site.ExtCouple
public import Nyll.EtaleHomotopy.Site.ExtSpectralSequence
public import Nyll.EtaleHomotopy.Site.ExtSpectralSequenceFunctor
public import Nyll.EtaleHomotopy.Site.ExtensionCohomology
public import Nyll.EtaleHomotopy.Site.FiltrationMap
public import Nyll.EtaleHomotopy.Site.FiniteProduct
public import Nyll.EtaleHomotopy.Site.FirstCohomology
public import Nyll.EtaleHomotopy.Site.FirstQuadrant
public import Nyll.EtaleHomotopy.Site.GlobalSections
public import Nyll.EtaleHomotopy.Site.GradedCouple
public import Nyll.EtaleHomotopy.Site.InitialCouple
public import Nyll.EtaleHomotopy.Site.InitialHom
public import Nyll.EtaleHomotopy.Site.IteratedInternal
public import Nyll.EtaleHomotopy.Site.KanEvaluation
public import Nyll.EtaleHomotopy.Site.LeftExtensionExact
public import Nyll.EtaleHomotopy.Site.LeftExtensionParts
public import Nyll.EtaleHomotopy.Site.LevelCohomology
public import Nyll.EtaleHomotopy.Site.LevelCover
public import Nyll.EtaleHomotopy.Site.LevelSystems
public import Nyll.EtaleHomotopy.Site.MappedCycles
public import Nyll.EtaleHomotopy.Site.NegativeColumns
public import Nyll.EtaleHomotopy.Site.NeighborhoodCone
public import Nyll.EtaleHomotopy.Site.NeighborhoodFunctor
public import Nyll.EtaleHomotopy.Site.OrdinaryBaseChange
public import Nyll.EtaleHomotopy.Site.OverAdjunction
public import Nyll.EtaleHomotopy.Site.PresheafResolution
public import Nyll.EtaleHomotopy.Site.ReindexCohomology
public import Nyll.EtaleHomotopy.Site.ReindexConstant
public import Nyll.EtaleHomotopy.Site.ReindexRestriction
public import Nyll.EtaleHomotopy.Site.ResolutionCycles
public import Nyll.EtaleHomotopy.Site.ResolutionPullback
public import Nyll.EtaleHomotopy.Site.RestrictedResolution
public import Nyll.EtaleHomotopy.Site.RestrictionAdjunctions
public import Nyll.EtaleHomotopy.Site.RestrictionBaseChange
public import Nyll.EtaleHomotopy.Site.RestrictionExact
public import Nyll.EtaleHomotopy.Site.RestrictionInjective
public import Nyll.EtaleHomotopy.Site.SectionsCone
public import Nyll.EtaleHomotopy.Site.SectionsLimit
public import Nyll.EtaleHomotopy.Site.Sheaf
public import Nyll.EtaleHomotopy.Site.SheafResolution
public import Nyll.EtaleHomotopy.Site.ShiftComparison
public import Nyll.EtaleHomotopy.Site.SimplexChains
public import Nyll.EtaleHomotopy.Site.SiteAdjunction
public import Nyll.EtaleHomotopy.Site.SiteExact
public import Nyll.EtaleHomotopy.Site.SiteFlat
public import Nyll.EtaleHomotopy.Site.SiteMap
public import Nyll.EtaleHomotopy.Site.SiteNeighborhood
public import Nyll.EtaleHomotopy.Site.SpectralComparison
public import Nyll.EtaleHomotopy.Site.SpectralSequenceMap
public import Nyll.EtaleHomotopy.Site.StableTerms
public import Nyll.EtaleHomotopy.Site.StageHom
public import Nyll.EtaleHomotopy.Site.StalkExact
public import Nyll.EtaleHomotopy.Site.Stalks
public import Nyll.EtaleHomotopy.Site.SystemBaseChange
public import Nyll.EtaleHomotopy.Site.SystemChains
public import Nyll.EtaleHomotopy.Site.SystemComparison
public import Nyll.EtaleHomotopy.Site.SystemInjective
public import Nyll.EtaleHomotopy.Site.Topology
public import Nyll.EtaleHomotopy.Site.TowerComparison
public import Nyll.EtaleHomotopy.Site.VerticalPullback
public import Nyll.EtaleHomotopy.Site.Whole
public import Nyll.EtaleHomotopy.Site.WholeBaseChange

/-!
# The étale site and cohomology of a simplicial scheme

This entry point collects the levelwise étale site, its functors on
sheaves, the geometric point and global section criteria, and the
convergent spectral sequence from the cohomology of the levels.

The main interfaces are `EtaleHomotopy.etaleTopology`,
`EtaleHomotopy.cohomology`, `EtaleHomotopy.etaleFirstPageNatIso`,
`EtaleHomotopy.etaleConvergenceNatIso` and
`EtaleHomotopy.etaleSpectralPullback`.
-/
