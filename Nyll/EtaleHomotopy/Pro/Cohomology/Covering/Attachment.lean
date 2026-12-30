/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Covering.Open
public import Nyll.EtaleHomotopy.Pro.Cohomology.Covering.Inverse
public import Nyll.EtaleHomotopy.Pro.Cohomology.Excision.Attachment

/-!
# Attaching cells in the comparison over coverings

Use the neighborhood square in the realization. The strong deformation
retractions and the excision property both persist for integral chains
on all simplicial coverings.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace EtaleHomotopy.CartesianCover

open Excision

/-- Singular simplices of a strong deformation retract give an equivalence over coverings. -/
theorem deformation {U V : TopCat.{u}} {i : U ⟶ V} (H : StrongDeformation i) :
    IntegralEquivalence (TopCat.toSSet.map i) := by
  have h : SSet.Homotopy (TopCat.toSSet.map i ≫ TopCat.toSSet.map H.p) (𝟙 _) := by
    rw [← TopCat.toSSet.map_comp, H.retract, TopCat.toSSet.map_id]
    exact SSet.RelativeMorphism.Homotopy.refl _
  have k := H.homotopy.toSSet
  rw [TopCat.toSSet.map_comp, TopCat.toSSet.map_id] at k
  exact IntegralEquivalence.of_inverse h k

/-- The realization unit induces a homology equivalence over all coverings. -/
def RealizationComparison (X : SSet.{u}) : Prop :=
  IntegralEquivalence (sSetTopAdj.unit.app X)

namespace RealizationComparison

variable {A B D P : SSet.{u}} {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ P} {b : D ⟶ P}

private theorem naturality (f : A ⟶ B) :
    sSetTopAdj.unit.app A ≫ TopCat.toSSet.map (SSet.toTop.map f) =
      f ≫ sSetTopAdj.unit.app B :=
  (sSetTopAdj.unit.naturality f).symm

/-- Realization comparison is preserved by closed attachments with an open
neighborhood deformation retraction. -/
theorem of_attachment [Mono t] (sq : IsPushout t l r b)
    (H : NeighborhoodDeformation (SSet.toTop.map t))
    (hA : RealizationComparison A) (hB : RealizationComparison B) (hD : RealizationComparison D) :
    RealizationComparison P := by
  let F := SSet.toTop
  let G := TopCat.toSSet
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
  have hE : CoverExcision (sq'.map G) :=
    neighborhood_excision (sq.map F) H.closed H.U H.contains H.isOpen
  have : Mono v := mono_inclusion _
  refine (equivalence_iff_excision sq (sq'.map G)
    (η.app A ≫ G.map i) (η.app B) (η.app D ≫ G.map j) (η.app P)
    ?_ ?_ ?_ ?_ (IntegralEquivalence.comp hA (deformation H.deformation)) hB
      (IntegralEquivalence.comp hD (deformation H'))).mpr hE
  · rw [Category.assoc, ← G.map_comp, show i ≫ v = F.map t from rfl]
    exact naturality t
  · have e : i ≫ q = F.map l ≫ j := Space.restriction_comm (sq.map F) H.contains
    rw [Category.assoc, ← G.map_comp, e, G.map_comp, ← Category.assoc]
    exact congrArg (· ≫ G.map j) (naturality l)
  · exact naturality r
  · rw [Category.assoc, ← G.map_comp, show j ≫ w = F.map b from rfl]
    exact naturality b

end RealizationComparison

end EtaleHomotopy.CartesianCover
