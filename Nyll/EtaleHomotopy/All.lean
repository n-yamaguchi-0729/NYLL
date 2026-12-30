/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.ArtinMazur.Independence
public import Nyll.EtaleHomotopy.ArtinMazur.RowColimit
public import Nyll.EtaleHomotopy.Bisimplicial.All
public import Nyll.EtaleHomotopy.Cech.All
public import Nyll.EtaleHomotopy.Comparison.AssociatedAbelianTransport
public import Nyll.EtaleHomotopy.Comparison.BaseChangeContinuous
public import Nyll.EtaleHomotopy.Comparison.BaseChangeNaturality
public import Nyll.EtaleHomotopy.Comparison.ConnectedComparisons
public import Nyll.EtaleHomotopy.Comparison.ConstantNaturality
public import Nyll.EtaleHomotopy.Comparison.FrameFull
public import Nyll.EtaleHomotopy.Comparison.LocallyConstant
public import Nyll.EtaleHomotopy.Comparison.PointedLocalEquivalence
public import Nyll.EtaleHomotopy.Comparison.PointedLocalMap
public import Nyll.EtaleHomotopy.Comparison.SetNaturality
public import Nyll.EtaleHomotopy.Comparison.SetRefinement
public import Nyll.EtaleHomotopy.Comparison.SetRepresentations
public import Nyll.EtaleHomotopy.Comparison.SliceConstant
public import Nyll.EtaleHomotopy.Comparison.TypeFrame
public import Nyll.EtaleHomotopy.Components.All
public import Nyll.EtaleHomotopy.Descent.All
public import Nyll.EtaleHomotopy.Fibration.All
public import Nyll.EtaleHomotopy.Finiteness.ConnectedObstruction
public import Nyll.EtaleHomotopy.Finiteness.FundamentalGroup
public import Nyll.EtaleHomotopy.Finiteness.LocalComparison
public import Nyll.EtaleHomotopy.Finiteness.LocalSystems
public import Nyll.EtaleHomotopy.Finiteness.Naturality
public import Nyll.EtaleHomotopy.Finiteness.PointedCohomology
public import Nyll.EtaleHomotopy.Finiteness.PointedInitial
public import Nyll.EtaleHomotopy.Finiteness.PointedObstruction
public import Nyll.EtaleHomotopy.Finiteness.PointedRefinement
public import Nyll.EtaleHomotopy.Finiteness.Type
public import Nyll.EtaleHomotopy.Finiteness.Vertices
public import Nyll.EtaleHomotopy.Hypercover.Nonrigid
public import Nyll.EtaleHomotopy.Pro.All
public import Nyll.EtaleHomotopy.Relative.DegreeAdjunction
public import Nyll.EtaleHomotopy.Relative.DegreePullback
public import Nyll.EtaleHomotopy.Relative.FiberComparison
public import Nyll.EtaleHomotopy.Relative.Fibered
public import Nyll.EtaleHomotopy.Relative.GaloisCategory
public import Nyll.EtaleHomotopy.Relative.GaloisPullback
public import Nyll.EtaleHomotopy.Relative.MarkedDegenerate
public import Nyll.EtaleHomotopy.Relative.MarkedVertex
public import Nyll.EtaleHomotopy.Relative.NaiveGeometry
public import Nyll.EtaleHomotopy.Relative.NaiveInjective
public import Nyll.EtaleHomotopy.Relative.NaiveRefinement
public import Nyll.EtaleHomotopy.Relative.PairType
public import Nyll.EtaleHomotopy.Relative.SingularFiber
public import Nyll.EtaleHomotopy.Relative.SingularKan
public import Nyll.EtaleHomotopy.Rigid.All
public import Nyll.EtaleHomotopy.Site.All
public import Nyll.EtaleHomotopy.Tensor.Combinatorial
public import Nyll.EtaleHomotopy.Tensor.Naturality
public import Nyll.EtaleHomotopy.TopologicalType.PointedComponents
public import Nyll.EtaleHomotopy.Whitehead.Criterion

/-!
# Étale homotopy of simplicial schemes

The library includes the simplicial étale site, the spectral sequence of its
levels, hypercover resolutions, cohomological descent, strict étale and Čech topological
types, comparison with the Artin–Mazur type, the finite tensor formula
and the comparison of connected components.
-/
