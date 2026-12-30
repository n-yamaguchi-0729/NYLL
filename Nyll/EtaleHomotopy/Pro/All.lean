/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Adjunction
public import Nyll.EtaleHomotopy.Pro.Cohomology.Classes
public import Nyll.EtaleHomotopy.Pro.Cohomology.Excision.Attachment
public import Nyll.EtaleHomotopy.Pro.Cohomology.Homotopy
public import Nyll.EtaleHomotopy.Pro.Cohomology.IntegralComparison
public import Nyll.EtaleHomotopy.Pro.Cohomology.RealizationIso
public import Nyll.EtaleHomotopy.Pro.Cohomology.RealizationSimplex
public import Nyll.EtaleHomotopy.Pro.Cohomology.Subdivision.QuasiIso
public import Nyll.EtaleHomotopy.Pro.Completion.Forget
public import Nyll.EtaleHomotopy.Pro.Completion.FundamentalGroup
public import Nyll.EtaleHomotopy.Pro.Completion.PointedHomotopy
public import Nyll.EtaleHomotopy.Pro.Completion.SharpCohomology
public import Nyll.EtaleHomotopy.Pro.Completion.SharpFundamentalGroup
public import Nyll.EtaleHomotopy.Pro.Completion.TowerFundamentalGroup
public import Nyll.EtaleHomotopy.Pro.Completion.WeakEquivalence
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.ClassificationNaturality
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.EdgeDetection
public import Nyll.EtaleHomotopy.Pro.HomLimColim
public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Realization
public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Skeleton
public import Nyll.EtaleHomotopy.Pro.Homotopy.Difference.Realization
public import Nyll.EtaleHomotopy.Pro.Homotopy.Higher.Sharp
public import Nyll.EtaleHomotopy.Pro.Homotopy.ProComponents
public import Nyll.EtaleHomotopy.Pro.Homotopy.Representatives
public import Nyll.EtaleHomotopy.Pro.Homotopy.Transport.Naturality
public import Nyll.EtaleHomotopy.Pro.Homotopy.Transport.Realization
public import Nyll.EtaleHomotopy.Pro.LocalSystem.ConstantColimit
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Comparison
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Criterion
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.ModelChange
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.CylinderCochains
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.CylinderComparison
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.CylinderNaturality
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.Evaluation
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.Extension
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.RelativeChange
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.RelativePrimitivePull
public import Nyll.EtaleHomotopy.Pro.LocalSystem.ProNaturality
public import Nyll.EtaleHomotopy.Pro.Refinement
public import Nyll.EtaleHomotopy.Pro.Reflection.FullyFaithful
public import Nyll.EtaleHomotopy.Pro.Reflection.QuotientComparison
public import Nyll.EtaleHomotopy.Pro.Slices.ObstructionStage

/-!
# Pro-objects and pro-simplicial sets

Cofiltered diagrams, pro-morphisms, cofinality, continuous extension of
contravariant functors, pro-homotopy types, and cohomology with constant
and local coefficients. The constructions follow Friedlander,
*Étale Homotopy of Simplicial Schemes*, §§4–6.
-/
