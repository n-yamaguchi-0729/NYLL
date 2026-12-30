/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Tensor.Homotopy
public import Nyll.EtaleHomotopy.Tensor.Interval

/-!
# Descent to the homotopy category of simplicial schemes

The tensor of a simplicial scheme is the degreewise copower. Thus the
cylinder formula applies both to the homotopy relation of Stacks 019K
and to the combinatorial homotopies of simplicial objects. In particular
homotopy equivalences induce isomorphisms in the pro-homotopy category.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {P : PointFamily.{u}} {X Y : P.Base} {f g : X ⟶ Y}

/-- Corollary 4.8 for an arbitrary zigzag of interval homotopies. -/
theorem etaleTypeMap_eq_of_homotopic (h : SimplicialObject.Homotopic.{u} f.hom g.hom) :
    ProSSet.toProHoSSet.map (etaleTypeMap f) = ProSSet.toProHoSSet.map (etaleTypeMap g) := by
  let F (a : X.obj ⟶ Y.obj) :=
    ProSSet.toProHoSSet.map (etaleTypeMap (ObjectProperty.homMk a : X ⟶ Y))
  suffices ∀ {a b : X.obj ⟶ Y.obj}, SimplicialObject.Homotopic.{u} a b → F a = F b from this h
  intro a b hab
  induction hab with
  | rel a b hab =>
    obtain ⟨H, h₀, h₁⟩ := hab
    exact etaleTypeMap_eq_of_homotopy (ObjectProperty.homMk H : tensorBase X Δ[1] ⟶ Y)
      (ObjectProperty.hom_ext _ (NatTrans.ext (funext h₀)))
      (ObjectProperty.hom_ext _ (NatTrans.ext (funext h₁)))
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Corollary 4.8 for a combinatorial simplicial homotopy. -/
theorem etaleTypeMap_eq_of_simplicialHomotopy (H : SimplicialObject.Homotopy f.hom g.hom) :
    ProSSet.toProHoSSet.map (etaleTypeMap f) = ProSSet.toProHoSSet.map (etaleTypeMap g) :=
  etaleTypeMap_eq_of_homotopic (.rel _ _ (exists_intervalHomotopy H))

/-- The generating homotopies of the homotopy category of admissible bases. -/
def PointFamily.homotopyRel (P : PointFamily.{u}) : HomRel P.Base :=
  fun _ _ f g => Nonempty (SimplicialObject.Homotopy f.hom g.hom)

/-- The étale topological type after passing to homotopy classes in
the source and to the homotopy category at each target stage. -/
def etaleHomotopyType (P : PointFamily.{u}) :
    CategoryTheory.Quotient P.homotopyRel ⥤ ProHoSSet.{u} :=
  CategoryTheory.Quotient.lift P.homotopyRel (etaleTopologicalType P ⋙ ProSSet.toProHoSSet)
    fun _ _ _ _ ⟨H⟩ => etaleTypeMap_eq_of_simplicialHomotopy H

/-- The descended functor recovers the original functor on representatives. -/
theorem etaleHomotopyType_spec (P : PointFamily.{u}) :
    CategoryTheory.Quotient.functor P.homotopyRel ⋙ etaleHomotopyType P =
      etaleTopologicalType P ⋙ ProSSet.toProHoSSet :=
  CategoryTheory.Quotient.lift_spec _ _ _

private theorem homotopic_of_chain {A B : SimplicialObject Scheme.{u}} {a b : A ⟶ B}
    (h : Relation.EqvGen (fun i j : A ⟶ B => Nonempty (SimplicialObject.Homotopy i j)) a b) :
    SimplicialObject.Homotopic.{u} a b :=
  Relation.EqvGen.mono (fun _ _ ⟨H⟩ => exists_intervalHomotopy H) _ _ h

/-- A simplicial homotopy equivalence induces an isomorphism of pro-homotopy types. -/
theorem isIso_etaleTypeMap_of_homotopyEquivalence
    (hf : SimplicialObject.homotopyEquivalences Scheme f.hom) :
    IsIso (ProSSet.toProHoSSet.map (etaleTypeMap f)) := by
  obtain ⟨a, ha, hb⟩ := hf
  let g : Y ⟶ X := ObjectProperty.homMk a
  refine ⟨ProSSet.toProHoSSet.map (etaleTypeMap g), ?_, ?_⟩
  · rw [← Functor.map_comp, ← etaleTypeMap_comp, etaleTypeMap_eq_of_homotopic
      (f := f ≫ g) (g := 𝟙 X) (homotopic_of_chain ha), etaleTypeMap_id, ProSSet.toProHoSSet.map_id]
  · rw [← Functor.map_comp, ← etaleTypeMap_comp, etaleTypeMap_eq_of_homotopic
      (f := g ≫ f) (g := 𝟙 Y) (homotopic_of_chain hb), etaleTypeMap_id, ProSSet.toProHoSSet.map_id]

end EtaleHomotopy
