/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Covering.Tracks
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# A vertex criterion for lifting simplicial maps

A choice of lift at each vertex extends to a simplicial lift precisely
when all the edge transports agree with these choices. The lift is
unique. On a connected source it is enough to check equality of two
lifts at a single vertex.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.CartesianCover

variable {A B C : SSet.{u}} {p : A ⟶ B} (hp : CartesianCover p)

private def first (i : SimplexCategoryᵒᵖ) : i ⟶ op ⦋0⦌ :=
  (SimplexCategory.const _ _ 0).op

private theorem edge_to {i : SimplexCategoryᵒᵖ} (a : i ⟶ op ⦋0⦌) :
    ∃ e : i ⟶ op ⦋1⦌, e ≫ (SimplexCategory.δ 1).op = first i ∧
      e ≫ (SimplexCategory.δ 0).op = a := by
  obtain ⟨⟨n⟩⟩ := i
  let j := a.unop.toOrderHom 0
  refine ⟨(SSet.stdSimplex.edge.{0} n 0 j (Fin.zero_le _)).down.op, ?_, ?_⟩
  · apply Quiver.Hom.unop_inj
    ext k
    fin_cases k
    rfl
  · apply Quiver.Hom.unop_inj
    ext k
    fin_cases k
    rfl

private theorem map_twice (X : SSet.{u}) {i j k : SimplexCategoryᵒᵖ}
    (f : i ⟶ j) (g : j ⟶ k) (x : X.obj i) :
    X.map g (X.map f x) = X.map (f ≫ g) x :=
  ConcreteCategory.congr_hom (X.map_comp f g).symm x

include hp

private theorem lift_vertex (f : C ⟶ B) (s : C _⦋0⦌ → A _⦋0⦌)
    (h : ∀ e : C _⦋1⦌, Tracks p (f.app _ e) (s (C.δ 1 e)) (s (C.δ 0 e)))
    {i : SimplexCategoryᵒᵖ} (x : C.obj i) (y : A.obj i)
    (ey : p.app _ y = f.app _ x) (hy : A.map (first i) y = s (C.map (first i) x))
    (a : i ⟶ op ⦋0⦌) : A.map a y = s (C.map a x) := by
  obtain ⟨e, he, he'⟩ := edge_to a
  have h' := h (C.map e x)
  have d (X : SSet.{u}) (z : X.obj i) :
      X.δ 1 (X.map e z) = X.map (first i) z ∧ X.δ 0 (X.map e z) = X.map a z :=
    ⟨(map_twice X _ _ z).trans (congrArg (fun b ↦ X.map b z) he),
      (map_twice X _ _ z).trans (congrArg (fun b ↦ X.map b z) he')⟩
  rw [(d C x).1, (d C x).2] at h'
  refine hp.unique_tgt ⟨A.map e y, ?_, (d A y).1.trans hy, (d A y).2⟩ h'
  rw [p.naturality_apply, f.naturality_apply, ey]

/-- Extend compatible vertex lifts to a simplicial map. -/
theorem lift_vertices (f : C ⟶ B) (s : C _⦋0⦌ → A _⦋0⦌)
    (hs : ∀ x, p.app _ (s x) = f.app _ x)
    (h : ∀ e : C _⦋1⦌, Tracks p (f.app _ e) (s (C.δ 1 e)) (s (C.δ 0 e))) :
    ∃ g : C ⟶ A, g ≫ p = f ∧ ∀ x : C _⦋0⦌, g.app _ x = s x := by
  have ex := fun i (x : C.obj i) ↦ hp.exists_lift (first i) (f.app _ x)
    (s (C.map (first i) x)) ((hs _).trans (f.naturality_apply _ x))
  choose g eg hg using ex
  have w := fun i x ↦ hp.lift_vertex f s h x (g i x) (hg i x) (eg i x)
  refine ⟨⟨fun i ↦ TypeCat.ofHom (g i), ?_⟩, ?_, ?_⟩
  · intro i j a
    refine ConcreteCategory.hom_ext _ _ fun x ↦ hp.ext (first j) ?_ ?_
    · change p.app _ (g j (C.map a x)) = p.app _ (A.map a (g i x))
      rw [hg, p.naturality_apply, hg, f.naturality_apply]
    · exact (eg j _).trans ((congrArg s (map_twice C a _ x)).trans
        (((w i x _).symm).trans (map_twice A a _ _).symm))
  · exact SSet.hom_ext fun i ↦ ConcreteCategory.hom_ext _ _ (hg i)
  · intro x
    have h₀ : first (op ⦋0⦌) = 𝟙 _ := by
      apply Quiver.Hom.unop_inj
      ext k
      fin_cases k
      rfl
    have e := eg _ x
    rw [h₀, A.map_id, C.map_id] at e
    exact e

/-- Agreement of lifts on vertices implies equality. -/
theorem map_ext {f g : C ⟶ A} (e : f ≫ p = g ≫ p)
    (h : ∀ x : C _⦋0⦌, f.app _ x = g.app _ x) : f = g := by
  refine SSet.hom_ext fun i ↦ ConcreteCategory.hom_ext _ _ fun x ↦ hp.ext (first i)
    (ConcreteCategory.congr_hom (NatTrans.congr_app e i) x) ?_
  exact (f.naturality_apply (first i) x).symm.trans
    ((h _).trans (g.naturality_apply _ _))

/-- Two lifts from a connected simplicial set agreeing at one vertex agree everywhere. -/
theorem map_ext_connected [C.IsPreconnected] {f g : C ⟶ A} (e : f ≫ p = g ≫ p)
    (x : C _⦋0⦌) (h : f.app _ x = g.app _ x) : f = g := by
  have rel (a b : C _⦋0⦌) : f.app _ a = g.app _ a ↔ f.app _ b = g.app _ b := by
    have hab := (SSet.π₀.mk_eq_mk_iff a b).mp (Subsingleton.elim _ _)
    induction hab with
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    | rel a b v =>
      obtain ⟨v⟩ := v
      have he : p.app _ (f.app _ v.edge) = p.app _ (g.app _ v.edge) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app e _) v.edge
      have u (q : C ⟶ A) : A.δ 1 (q.app _ v.edge) = q.app _ a ∧
          A.δ 0 (q.app _ v.edge) = q.app _ b :=
        ⟨(SSet.δ_naturality_apply q _ _).symm.trans (congrArg _ v.src_eq),
          (SSet.δ_naturality_apply q _ _).symm.trans (congrArg _ v.tgt_eq)⟩
      constructor
      · intro ha
        have e' := hp.ext (SimplexCategory.δ 1).op he
          ((u f).1.trans (ha.trans (u g).1.symm))
        exact (u f).2.symm.trans ((congrArg (A.δ 0) e').trans (u g).2)
      · intro hb
        have e' := hp.ext (SimplexCategory.δ 0).op he
          ((u f).2.trans (hb.trans (u g).2.symm))
        exact (u f).1.symm.trans ((congrArg (A.δ 1) e').trans (u g).1)
  exact hp.map_ext e fun y ↦ (rel x y).mp h

end EtaleHomotopy.CartesianCover
