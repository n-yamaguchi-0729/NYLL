/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Covering.Vertices
public import Mathlib.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.Homotopy

/-!
# Transporting lifts of maps

The vertical edges of a simplicial homotopy transport a lift of its
initial map to a lift of its final map. Triangulating the square over
each edge shows that the transported vertices determine a simplicial
map. Transport can also be run backwards.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.CartesianCover

variable {A B C : SSet.{u}} {p : A ⟶ B} (hp : CartesianCover p)
  {f g : C ⟶ B} (H : SimplicialObject.Homotopy f g) {u v : C ⟶ A}

/-- The endpoint relation for two lifts of homotopic maps. -/
def Along (p : A ⟶ B) (H : SimplicialObject.Homotopy f g) (u v : C ⟶ A) : Prop :=
  ∀ x : C _⦋0⦌, Tracks p (H.h 0 x) (u.app _ x) (v.app _ x)

private theorem tracks_map {u : C ⟶ A} (hu : u ≫ p = f)
    {x y : C _⦋0⦌} (e : C.Edge x y) :
    Tracks p (e.map f).edge (u.app _ x) (u.app _ y) :=
  ⟨(e.map u).edge, ConcreteCategory.congr_hom (NatTrans.congr_app hu _) e.edge,
    (e.map u).src_eq, (e.map u).tgt_eq⟩

include hp

/-- Lift the final map by transport along the vertical edges of the homotopy. -/
theorem transport (hu : u ≫ p = f) : ∃ v : C ⟶ A, v ≫ p = g ∧ Along p H u v := by
  have h (x : C _⦋0⦌) : p.app _ (u.app _ x) = B.δ 1 (H.h 0 x) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hu _) x).trans
      (SSet.Edge.ofSimplicialObjectHomotopy H x).src_eq.symm
  choose s hs using fun x ↦ hp.exists_track (h x)
  have hg (x : C _⦋0⦌) : p.app _ (s x) = g.app _ x :=
    (hs x).tgt.trans (SSet.Edge.ofSimplicialObjectHomotopy H x).tgt_eq
  have w {x y : C _⦋0⦌} (e : C.Edge x y) : Tracks p (e.map g).edge (s x) (s y) :=
    hp.tracks_of_comp (SSet.Edge.CompStruct.ofSimplicialObjectHomotopy' H e) (hs x)
      (hp.tracks_comp (SSet.Edge.CompStruct.ofSimplicialObjectHomotopy H e)
        (tracks_map hu e) (hs y))
  obtain ⟨v, hv, ev⟩ := hp.lift_vertices g s hg (fun e ↦ w (SSet.Edge.mk' e))
  exact ⟨v, hv, fun x ↦ (ev x).symm ▸ hs x⟩

/-- Recover transport along the first edge of a triangle. -/
theorem tracks_first {x y z : A _⦋0⦌} {a b c : B _⦋0⦌}
    {r : B.Edge a b} {s : B.Edge b c} {t : B.Edge a c}
    (h : r.CompStruct s t) (hs : Tracks p s.edge y z) (ht : Tracks p t.edge x z) :
    Tracks p r.edge x y := by
  obtain ⟨w, hw⟩ := hp.exists_track (e := r.edge) (ht.src.trans (t.src_eq.trans r.src_eq.symm))
  exact hp.unique_src (hp.tracks_of_comp h hw ht) hs ▸ hw

/-- Recover the initial lift from the final one. -/
theorem transport_reverse (hv : v ≫ p = g) : ∃ u : C ⟶ A, u ≫ p = f ∧ Along p H u v := by
  have h (x : C _⦋0⦌) : p.app _ (v.app _ x) = B.δ 0 (H.h 0 x) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hv _) x).trans
      (SSet.Edge.ofSimplicialObjectHomotopy H x).tgt_eq.symm
  choose s hs using fun x ↦ hp.exists_track_reverse (h x)
  have hf (x : C _⦋0⦌) : p.app _ (s x) = f.app _ x :=
    (hs x).src.trans (SSet.Edge.ofSimplicialObjectHomotopy H x).src_eq
  have w {x y : C _⦋0⦌} (e : C.Edge x y) : Tracks p (e.map f).edge (s x) (s y) :=
    hp.tracks_first (SSet.Edge.CompStruct.ofSimplicialObjectHomotopy H e) (hs y)
      (hp.tracks_comp (SSet.Edge.CompStruct.ofSimplicialObjectHomotopy' H e)
        (hs x) (tracks_map hv e))
  obtain ⟨u, hu, eu⟩ := hp.lift_vertices f s hf (fun e ↦ w (SSet.Edge.mk' e))
  exact ⟨u, hu, fun x ↦ (eu x).symm ▸ hs x⟩

end EtaleHomotopy.CartesianCover
