/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.VanKampen
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Open
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.Realization.Equivalence
public import Nyll.EtaleHomotopy.Pro.Completion.FundamentalGroup
public import Nyll.EtaleHomotopy.Pro.Cohomology.Excision.Attachment

/-!
# Realization comparison for a cell attachment

The realization of a pushout along a cofibration has an excisive
neighborhood square. The strong deformation retractions on its two
smaller corners let us apply the gluing result to the realization unit.
-/

@[expose] public section

open CategoryTheory Limits

universe u v

namespace EtaleHomotopy

open EdgeCocycle Excision

/-- Singular edge transport is unchanged by a strong deformation retraction. -/
theorem Excision.StrongDeformation.comparison {A B : TopCat.{u}} {t : A ⟶ B}
    (H : StrongDeformation t) (G : Type v) [Group G] :
    Comparison G (TopCat.toSSet.map t) := by
  have h : SSet.Homotopy (TopCat.toSSet.map t ≫ TopCat.toSSet.map H.p) (𝟙 _) := by
    rw [← TopCat.toSSet.map_comp, H.retract, TopCat.toSSet.map_id]
    exact SSet.RelativeMorphism.Homotopy.refl _
  have k := H.homotopy.toSSet
  rw [TopCat.toSSet.map_comp, TopCat.toSSet.map_id] at k
  have := isEquivalence_mapFundamentalGroupoid_of_homotopy h k
  exact Comparison.of_isEquivalence _ _

/-- The comparison of edge transport on a simplicial set and its realization. -/
def TransportComparison (G : Type v) [Group G] (X : SSet.{u}) : Prop :=
  Comparison G (sSetTopAdj.unit.app X)

namespace TransportComparison

variable {G : Type u} [Group G]
  {A B D P : SSet.{u}} {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ P} {b : D ⟶ P}

/-- A closed attachment with a neighborhood deformation preserves the comparison. -/
theorem of_attachment (sq : IsPushout t l r b)
    (H : NeighborhoodDeformation (SSet.toTop.map t))
    (hA : TransportComparison G A) (hB : TransportComparison G B) (hD : TransportComparison G D) :
    TransportComparison G P := by
  let F := SSet.toTop
  let S := TopCat.toSSet
  let η := sSetTopAdj.unit
  let i := Space.into (F.map t) H.contains
  let j := Space.old (F.map r) (F.map b) H.U
  let q := Space.attach (F.map r) (F.map b) H.U
  let v := Subdivision.inclusion H.U
  let w := Subdivision.inclusion (Space.neighborhood (F.map r) (F.map b) H.U)
  have sq' : CommSq v q (F.map r) w :=
    subspaceSquare (F.map r) (Space.mapsTo_neighborhood _ _ _)
  have H' : StrongDeformation j :=
    H.deformation.pushout (Space.restriction (sq.map F) H.closed H.contains H.isOpen)
  have : Mono v := mono_inclusion _
  refine Comparison.of_gluing (α := η.app A ≫ S.map i) (β := η.app B)
    (γ := η.app D ≫ S.map j) (δ := η.app P) sq.toCommSq (sq'.map S)
    (Gluing.of_isPushout G sq)
    (Space.neighborhood_gluing G (sq.map F) H.closed H.U H.contains H.isOpen)
    ?_ ?_ (η.naturality r) ?_ (Comparison.comp hA (H.deformation.comparison G))
    hB (Comparison.comp hD (H'.comparison G))
  · rw [Category.assoc, ← S.map_comp, show i ≫ v = F.map t from rfl]
    exact η.naturality t
  · have e : i ≫ q = F.map l ≫ j := Space.restriction_comm (sq.map F) H.contains
    rw [Category.assoc, ← S.map_comp, e, S.map_comp, ← Category.assoc]
    exact congrArg (· ≫ S.map j) (η.naturality l)
  · rw [Category.assoc, ← S.map_comp, show j ≫ w = F.map b from rfl]
    exact η.naturality b

end TransportComparison

end EtaleHomotopy
