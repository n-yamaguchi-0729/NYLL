/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Low.Connected
public import Nyll.EtaleHomotopy.Whitehead.Low.Criterion
public import Nyll.EtaleHomotopy.Whitehead.Obstruction.EdgeCriterion
public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Induction

/-!
# From relative obstruction steps to weak equivalences

For each connected target the fundamental groupoid cocycle handles
the relative two-skeleton. The obstruction steps then solve both
extension problems at all finite coskeleton stages. Testing on the
connected stages of the original pro-objects suffices for detection.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial

universe w t u

namespace EtaleHomotopy.Whitehead.Stage

open Coskeleton PointedSSet HomotopyCategory

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q}
  (h : ProHoPointedSSet.CohomologicalEquivalence f)
  (hs : ∀ (Z : TopCat.{u}) (k : ℕ), Obstruction.Step Z k)

include h hs

/-- Every connected target stage admits an edge cocycle whose extension
suffices to solve both relative problems for any finite coskeleton. -/
theorem edgeCriterion_of_steps (T : ConnectedHoPointedSSet.{u}) (N : ℕ) :
    ∃ (G : Type u) (_ : Group G)
      (c : EdgeCocycle G ((pointed N).obj (singularModel T.obj)).right),
      EdgeCriterion f c := by
  let K := (pointed N).obj (singularModel T.obj)
  have : SSet.KanComplex K.right := kanComplex_coskeleton (singularModel T.obj).right N
  have : K.right.IsPreconnected := isPreconnected_coskeleton (singularModel T.obj).right N
  have : Nonempty (K.right _⦋0⦌) := ⟨SSet.yonedaEquiv K.hom⟩
  obtain ⟨G, inst, c, hc⟩ := exists_low_cocycle K.right
  refine ⟨G, inst, c, ?_⟩
  intro p r a b e
  obtain ⟨u, hu⟩ := hc (p.inclusion r) a b e
  exact p.solvable_of_triangles r h (hs (SSet.toTop.obj (representative T.obj).right)) N a u hu

/-- The two relative problems give a bijection on homotopy classes into
each positive coskeleton of a connected singular model. -/
theorem truncatedTest_of_steps (T : ConnectedHoPointedSSet.{u}) (k : ℕ) :
    TruncatedTest ((Pro.map connectedInclusion).map f) T.obj k := by
  obtain ⟨G, inst, c, hc⟩ := edgeCriterion_of_steps h hs T (k + 1)
  let K := (pointed (k + 1)).obj (singularModel T.obj)
  have : SSet.KanComplex K.right := kanComplex_coskeleton (singularModel T.obj).right (k + 1)
  have e := bijective_pull f (quotient.obj K)
    (fun r ↦ r.extends_of_edge h (K := K) c hc)
    (fun r ↦ r.separates_of_edge h (K := K) c hc)
  rw [Pro.map_comp] at e
  exact e

/-- The implication from (c) to (a) in Theorem 6.2, reduced to the
relative obstruction step for singular complexes in each dimension. -/
theorem weakEquivalence_of_steps :
    proWeakEquivalences ((Pro.map connectedInclusion).map f) := by
  exact weakEquivalence_of_truncatedTest _
    (fun i ↦ truncatedTest_of_steps h hs (P.diagram.obj i))
    (fun j ↦ truncatedTest_of_steps h hs (Q.diagram.obj j))

end EtaleHomotopy.Whitehead.Stage
