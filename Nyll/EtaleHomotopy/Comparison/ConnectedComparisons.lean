/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.PointedCriterion
public import Nyll.EtaleHomotopy.Comparison.PointedLocalComparison
public import Nyll.EtaleHomotopy.Fibration.RigidClassification
public import Nyll.EtaleHomotopy.Finiteness.FundamentalGroup
public import Nyll.EtaleHomotopy.Finiteness.LocalComparison

/-!
# The cohomological condition for the rigid and noetherian comparisons

The maps in Corollaries 6.3 and 7.2 both satisfy Theorem 6.2(c).
The equalities after applying the inclusion exhibit the precise maps
of pointed pro-homotopy types to which this calculation applies.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {P : PointFamily.{u}} {i : P.ι}

namespace PointedBase

variable (X : PointedBase P i) [(components.obj X.right.obj).IsConnected]

/-- The comparison with the rigid type in the connected category. -/
def connectedComparison :
    PointedHR.connectedProType X.basePoint (P.pt i) ⟶
      (PointedHR.connectedProType X.basePoint (P.pt i)).reindex X.toPointedHR :=
  (PointedHR.connectedProType X.basePoint (P.pt i)).reindexHom X.toPointedHR

theorem map_connectedComparison :
    (Pro.map connectedInclusion).map X.connectedComparison = X.comparison :=
  PointedHR.map_connectedReindex X.toPointedHR (P.pt i)

/-- The comparison in Corollary 6.3 satisfies Theorem 6.2(c). -/
theorem cohomologicalEquivalence_comparison :
    ProHoPointedSSet.CohomologicalEquivalence X.connectedComparison := by
  refine PointedHR.cohomologicalEquivalence_reindex X.toPointedHR X.isIso_π₁_comparison ?_
  intro U L D q
  exact X.isIso_pre_pointedLocalDiagram (U := U) D q

end PointedBase

namespace PointedNHR

variable {X : SimplicialObject Scheme.{u}} [(components.obj X).IsConnected]
  (hb : NoetherianLevels X) (x : P.spec i ⟶ X _⦋0⦌)

/-- The comparison with noetherian hypercovers in the connected category. -/
def connectedComparison :=
  letI := hb.locallyNoetherian
  letI := isCofiltered hb x
  (PointedHR.connectedProType x (P.pt i)).reindexHom (noetherianPointedHypercover x).ι

theorem map_connectedComparison :
    (Pro.map connectedInclusion).map (connectedComparison hb x) = comparison hb x (P.pt i) := by
  have := hb.locallyNoetherian
  have := isCofiltered hb x
  exact PointedHR.map_connectedReindex (noetherianPointedHypercover x).ι (P.pt i)

/-- The comparison in Corollary 7.2 satisfies Theorem 6.2(c). -/
theorem cohomologicalEquivalence_comparison :
    ProHoPointedSSet.CohomologicalEquivalence (connectedComparison hb x) := by
  have := hb.locallyNoetherian
  have := isCofiltered hb x
  refine PointedHR.cohomologicalEquivalence_reindex (noetherianPointedHypercover x).ι
    (isIso_π₁_comparison hb x (P.pt i)) ?_
  intro U L D q
  exact isIso_localComparison U D q hb

end PointedNHR

end EtaleHomotopy
