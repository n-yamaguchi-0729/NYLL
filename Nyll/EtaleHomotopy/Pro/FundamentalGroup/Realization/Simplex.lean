/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Attachment
public import Nyll.EtaleHomotopy.Pro.Cohomology.RealizationSimplex

/-!
# Transport on the standard simplex

The contraction to a vertex gives a simplicial homotopy inverse to
the realization unit on a simplex: the unit on a point is invertible,
and the singular realization of the contraction is again a homotopy.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

universe u v

namespace EtaleHomotopy.TransportComparison

open EdgeCocycle

variable {G : Type v} [Group G] {X Y : SSet.{u}}

/-- Transport comparison is invariant under simplicial isomorphism. -/
theorem of_iso (e : X ≅ Y) (h : TransportComparison G X) : TransportComparison G Y := by
  let T := SSet.toTop ⋙ TopCat.toSSet
  have eq : sSetTopAdj.unit.app Y = e.inv ≫ sSetTopAdj.unit.app X ≫ T.map e.hom := by
    rw [show sSetTopAdj.unit.app X ≫ T.map e.hom = e.hom ≫ sSetTopAdj.unit.app Y from
      (sSetTopAdj.unit.naturality e.hom).symm, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  unfold TransportComparison
  rw [eq]
  exact (Comparison.of_iso G e.symm).comp
    (Comparison.comp h (Comparison.of_iso G (T.mapIso e)))

/-- Simplices satisfy the transport comparison. -/
theorem simplex (G : Type v) [Group G] (n : ℕ) : TransportComparison G (Δ[n] : SSet.{u}) := by
  let i : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
  let p := SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})
  let T := SSet.toTop ⋙ TopCat.toSSet
  let η : 𝟭 _ ⟶ T := sSetTopAdj.unit
  have : IsIso (η.app (Δ[0] : SSet.{u})) := isIso_realizationUnit_point
  let g := T.map p ≫ inv (η.app (Δ[0] : SSet.{u})) ≫ i
  have h : SSet.Homotopy (η.app (Δ[n] : SSet.{u}) ≫ g) (𝟙 _) := by
    dsimp only [g]
    rw [← Category.assoc, ← η.naturality p, Category.assoc, IsIso.hom_inv_id_assoc]
    exact standardSimplexContraction n
  have k : SSet.Homotopy (g ≫ η.app (Δ[n] : SSet.{u})) (𝟙 _) := by
    dsimp only [g]
    rw [Category.assoc, Category.assoc,
      show i ≫ η.app (Δ[n] : SSet.{u}) = η.app (Δ[0] : SSet.{u}) ≫ T.map i from η.naturality i,
      IsIso.inv_hom_id_assoc,
      ← T.map_comp, ← T.map_id]
    exact (realizeSimplicialHomotopy (standardSimplexContraction n)).toSSet
  have := isEquivalence_mapFundamentalGroupoid_of_homotopy h k
  exact Comparison.of_isEquivalence G (η.app _)

end EtaleHomotopy.TransportComparison
