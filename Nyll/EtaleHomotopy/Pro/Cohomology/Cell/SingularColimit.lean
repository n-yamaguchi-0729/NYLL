/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Compact
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# Singular simplices of sequential unions

Every singular simplex of a sequential union of closed T₁ subspaces
has compact image and hence lifts to one of the stages. The structure
maps are embeddings, so the lift is continuous and unique at each
stage that contains the image.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology Convexity Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Cell.Sequential

variable {F : ℕ ⥤ TopCat.{u}} {c : Cocone F} (hc : IsColimit c)
  (hs : ∀ n, IsClosedEmbedding (F.map (homOfLE (Nat.le_succ n))))
  [∀ n, T1Space (F.obj n)]

include hc hs

/-- Every singular simplex lifts to a stage of the filtration. -/
theorem exists_simplex {n : ℕ} (z : TopCat.toSSet.obj c.pt _⦋n⦌) :
    ∃ i, ∃ x : TopCat.toSSet.obj (F.obj i) _⦋n⦌,
      z = (TopCat.toSSet.map (c.ι.app i)).app _ x := by
  let σ := TopCat.toSSetObjEquiv _ _ z
  obtain ⟨i, hi⟩ := exists_stage hc hs (isCompact_range σ.continuous)
  choose u hu using fun t ↦ hi (Set.mem_range_self (f := ⇑σ) t)
  have hu' : Continuous u := by
    apply (ι_closed hc hs i).isEmbedding.continuous_iff.mpr
    rw [show (c.ι.app i) ∘ u = σ from funext hu]
    exact σ.continuous
  refine ⟨i, (TopCat.toSSetObjEquiv _ _).symm ⟨u, hu'⟩, ?_⟩
  exact (TopCat.toSSetObjEquiv _ _).injective (ContinuousMap.ext fun t ↦ (hu t).symm)

/-- The singular simplicial set functor preserves sequential colimits of
closed embeddings between T₁ spaces. -/
def singularIsColimit : IsColimit (TopCat.toSSet.mapCocone c) := by
  refine evaluationJointlyReflectsColimits _ fun ⟨⟨n⟩⟩ ↦
    Types.FilteredColimit.isColimitOf' _ _ (exists_simplex hc hs) ?_
  intro i x y e
  refine ⟨i, 𝟙 i, congrArg _ ?_⟩
  change (TopCat.toSSet.map (c.ι.app i)).app (op ⦋n⦌) x =
    (TopCat.toSSet.map (c.ι.app i)).app (op ⦋n⦌) y at e
  apply (TopCat.toSSetObjEquiv (F.obj i) (op ⦋n⦌)).injective
  refine ContinuousMap.ext fun t ↦ ι_injective hc hs i ?_
  exact congrArg (fun a ↦ TopCat.toSSetObjEquiv _ _ a t) e

end EtaleHomotopy.Cell.Sequential
