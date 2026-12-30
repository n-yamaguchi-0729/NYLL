/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Comparison
public import Nyll.EtaleHomotopy.Pro.Homotopy.CW.Open
public import Nyll.EtaleHomotopy.Pro.Cohomology.Excision.Attachment

/-!
# The realization unit and cellular attachment

Use a neighborhood deformation of the attaching subspace. In the
pushout the corresponding neighborhood deforms to the old space,
while the map on complementary open sets is a homeomorphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped Simplicial SSet

universe u

namespace EtaleHomotopy.CW.Comparison

open Excision

variable {A B D P : SSet.{u}} {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ P} {b : D ⟶ P}

private theorem into {Z : TopCat.{u}} {i : |A| ⟶ Z} (h : Comparison A)
    (H : StrongDeformation i) :
    simplicialWeakEquivalences (sSetTopAdj.unit.app A ≫ TopCat.toSSet.map i) := by
  let G := TopCat.toSSet
  have hi : G.map i ≫ G.map H.p = 𝟙 _ := by
    rw [← G.map_comp, H.retract, G.map_id]
  have hp : simplicialWeakEquivalences (G.map H.p) := by
    refine simplicialWeakEquivalence_of_deformation hi ?_
    rw [← G.map_comp, ← G.map_id]
    exact H.homotopy.toSSet
  apply simplicialWeakEquivalences.comp_mem _ _ h
  apply weak_cancel hp
  rw [hi]
  exact simplicialWeakEquivalences.id_mem _

/-- An attachment with a neighborhood deformation preserves the comparison. -/
theorem of_attachment [Mono t] (sq : IsPushout t l r b)
    (H : NeighborhoodDeformation (SSet.toTop.map t))
    (hA : Comparison A) (hB : Comparison B) (hD : Comparison D) : Comparison P := by
  let F := SSet.toTop
  let G := TopCat.toSSet
  let η := sSetTopAdj.unit
  let i := Space.into (F.map t) H.contains
  let j := Space.old (F.map r) (F.map b) H.U
  let q := Space.attach (F.map r) (F.map b) H.U
  let v := Subdivision.inclusion H.U
  let w := Subdivision.inclusion (Space.neighborhood (F.map r) (F.map b) H.U)
  have H' : StrongDeformation j :=
    H.deformation.pushout (Space.restriction (sq.map F) H.closed H.contains H.isOpen)
  obtain ⟨g, hg⟩ := Space.exists_inverse (sq.map F) H.closed
  refine open_gluing sq (F.map r) (Space.mapsTo_neighborhood (F.map r) (F.map b) H.U)
    (fun _ hx ↦ (Space.preimage_neighborhood (sq.map F) H.closed H.U H.contains).le hx)
    (Space.isOpen_neighborhood (sq.map F) H.closed H.U H.contains H.isOpen)
    (Set.range (F.map b))ᶜ
    (Space.isClosedEmbedding (sq.map F) H.closed).isClosed_range.isOpen_compl
    (fun y ↦ (em (y ∈ Set.range (F.map b))).imp_left Or.inl) g hg
    (Space.injOn_preimage (sq.map F) H.closed)
    (η.app A ≫ G.map i) (η.app B) (η.app D ≫ G.map j) (η.app P)
    (into hA H.deformation) hB (into hD H') ?_ ?_ ?_ ?_
  · rw [Category.assoc, ← G.map_comp, show i ≫ v = F.map t from rfl]
    exact η.naturality t
  · have e : i ≫ q = F.map l ≫ j := Space.restriction_comm (sq.map F) H.contains
    rw [Category.assoc, ← G.map_comp, e, G.map_comp, ← Category.assoc]
    exact congrArg (· ≫ G.map j) (η.naturality l)
  · exact η.naturality r
  · rw [Category.assoc, ← G.map_comp, show j ≫ w = F.map b from rfl]
    exact η.naturality b

end EtaleHomotopy.CW.Comparison
