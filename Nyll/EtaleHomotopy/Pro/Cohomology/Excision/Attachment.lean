/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Excision.Deformation

/-!
# Realization comparison under attachment

Suppose a simplicial pushout attaches along a monomorphism whose
realization has a neighborhood that strongly deformation retracts
onto the attaching locus. Comparing the pushout to the neighborhood
excision square propagates the integral realization theorem from
the first three corners to the fourth.
-/

@[expose] public section

open CategoryTheory Limits Topology

universe u

namespace EtaleHomotopy

open Excision

/-- A closed embedding equipped with an open neighborhood that strongly
deformation retracts onto its image. -/
structure NeighborhoodDeformation {A B : TopCat.{u}} (t : A ⟶ B) where
  /-- The attaching inclusion is a closed embedding. -/
  closed : IsClosedEmbedding t
  /-- An open neighborhood of its image. -/
  U : Set B
  /-- The neighborhood is open. -/
  isOpen : IsOpen U
  /-- Every point of the image belongs to the neighborhood. -/
  contains : Set.range t ⊆ U
  /-- The neighborhood deforms onto the attaching locus relative to that locus. -/
  deformation : StrongDeformation (Space.into t contains)

/-- Integral homology comparison for a simplicial set and its realization. -/
def IntegralComparison (A : SSet.{u}) : Prop :=
  QuasiIso (integralChains.map (sSetTopAdj.unit.app A))

namespace IntegralComparison

variable {A B D P : SSet.{u}} {t : A ⟶ B} {l : A ⟶ D} {r : B ⟶ P} {b : D ⟶ P}

private theorem naturality (f : A ⟶ B) :
    sSetTopAdj.unit.app A ≫ TopCat.toSSet.map (SSet.toTop.map f) =
      f ≫ sSetTopAdj.unit.app B :=
  (sSetTopAdj.unit.naturality f).symm

private theorem comp (h : IntegralComparison A) {T : TopCat.{u}} {j : SSet.toTop.obj A ⟶ T}
    (H : StrongDeformation j) :
    QuasiIso (integralChains.map (sSetTopAdj.unit.app A ≫ TopCat.toSSet.map j)) := by
  rw [integralChains.map_comp]
  have : QuasiIso (integralChains.map (sSetTopAdj.unit.app A)) := h
  have := H.quasiIso
  infer_instance

/-- The integral realization theorem is stable under pushouts along a
simplicial inclusion whose realization has a neighborhood deformation retraction. -/
theorem of_attachment [Mono t] (sq : IsPushout t l r b)
    (H : NeighborhoodDeformation (SSet.toTop.map t))
    (hA : IntegralComparison A) (hB : IntegralComparison B) (hD : IntegralComparison D) :
    IntegralComparison P := by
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
  have hE : IntegralExcision (sq'.map G) :=
    Space.neighborhood_excision (sq.map F) H.closed H.U H.contains H.isOpen
  have : Mono v := mono_inclusion _
  refine (quasiIso_iff_integralExcision sq (sq'.map G)
    (η.app A ≫ G.map i) (η.app B) (η.app D ≫ G.map j) (η.app P)
    ?_ ?_ ?_ ?_ (comp hA H.deformation) hB (comp hD H')).mpr hE
  · rw [Category.assoc, ← G.map_comp, show i ≫ v = F.map t from rfl]
    exact naturality t
  · have e : i ≫ q = F.map l ≫ j := Space.restriction_comm (sq.map F) H.contains
    rw [Category.assoc, ← G.map_comp, e, G.map_comp, ← Category.assoc]
    exact congrArg (· ≫ G.map j) (naturality l)
  · exact naturality r
  · rw [Category.assoc, ← G.map_comp, show j ≫ w = F.map b from rfl]
    exact naturality b

end IntegralComparison

end EtaleHomotopy
