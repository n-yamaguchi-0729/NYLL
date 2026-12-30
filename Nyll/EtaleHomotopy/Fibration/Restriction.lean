/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.FaceData

/-!
# Restricting a principal fibration to face data

The two cartesian squares over the endpoints of the interval give the
transition isomorphism. Its graph consists of pairs of vertices of
lifts of an edge. Lifting a triangle proves the cocycle condition.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {G : Type u} [Group G] {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}}

namespace FaceTransition

variable (B : RightSpace G (X _⦋0⦌)) {Y : Scheme.{u}} {p : Y ⟶ X _⦋1⦌}
  {s t : Y ⟶ B.Y} (hs : IsPullback p s (X.δ 1) B.p) (ht : IsPullback p t (X.δ 0) B.p)

/-- A common cartesian model of the two face pullbacks gives a transition. -/
def ofCartesian : FaceTransition G X where
  toRightSpace := B
  edge := hs.isoPullback.symm ≪≫ ht.isoPullback
  edge_over := by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ht.isoPullback_hom_fst,
      hs.isoPullback_inv_fst]

/-- The graph can be computed in the common model. -/
theorem rel_ofCartesian_iff (a : T ⟶ X _⦋1⦌) (x y : T ⟶ B.Y) :
    (ofCartesian B hs ht).Rel a x y ↔ ∃ b : T ⟶ Y, b ≫ p = a ∧ b ≫ s = x ∧ b ≫ t = y := by
  dsimp only [Rel, ofCartesian]
  constructor
  · rintro ⟨b, rfl, rfl, rfl⟩
    refine ⟨b ≫ hs.isoPullback.inv, ?_, ?_, ?_⟩
    · rw [Category.assoc, hs.isoPullback_inv_fst]
    · rw [Category.assoc, hs.isoPullback_inv_snd]
    · change _ = b ≫ (hs.isoPullback.inv ≫ ht.isoPullback.hom) ≫ pullback.snd _ _
      rw [Category.assoc, Category.assoc, ht.isoPullback_hom_snd]
  · rintro ⟨b, rfl, rfl, rfl⟩
    refine ⟨b ≫ hs.isoPullback.hom, ?_, ?_, ?_⟩
    · rw [Category.assoc, hs.isoPullback_hom_fst]
    · rw [Category.assoc, hs.isoPullback_hom_snd]
    · change (b ≫ hs.isoPullback.hom) ≫
        (hs.isoPullback.inv ≫ ht.isoPullback.hom) ≫ pullback.snd _ _ = _
      rw [Category.assoc, Category.assoc, hs.isoPullback.hom_inv_id_assoc,
        ht.isoPullback_hom_snd]

end FaceTransition

namespace PrincipalFibration

variable (P : PrincipalFibration G X)

theorem cartesian_face {n : ℕ} (i : Fin (n + 2)) :
    IsPullback (P.p.app (op ⦋n + 1⦌)) (P.Y.δ i) (X.δ i) (P.p.app (op ⦋n⦌)) :=
  P.cartesian (SimplexCategory.δ i).op

/-- The transition isomorphism induced by cartesianness of the endpoints. -/
def transition : FaceTransition G X :=
  FaceTransition.ofCartesian (P.level (op ⦋0⦌)) (P.cartesian_face 1) (P.cartesian_face 0)

theorem rel_iff (a : T ⟶ X _⦋1⦌) (x y : T ⟶ P.Y _⦋0⦌) :
    P.transition.Rel a x y ↔
      ∃ b : T ⟶ P.Y _⦋1⦌, b ≫ P.p.app (op ⦋1⦌) = a ∧ b ≫ P.Y.δ 1 = x ∧ b ≫ P.Y.δ 0 = y :=
  FaceTransition.rel_ofCartesian_iff _ _ _ _ _ _

theorem rel_edge (b : T ⟶ P.Y _⦋1⦌) :
    P.transition.Rel (b ≫ P.p.app (op ⦋1⦌)) (b ≫ P.Y.δ 1) (b ≫ P.Y.δ 0) :=
  (P.rel_iff _ _ _).mpr ⟨b, rfl, rfl, rfl⟩

theorem rel_map {Q : PrincipalFibration G X} (f : P.Y ⟶ Q.Y) (hf : f ≫ Q.p = P.p)
    {a : T ⟶ X _⦋1⦌} {x y : T ⟶ P.Y _⦋0⦌} (h : P.transition.Rel a x y) :
    Q.transition.Rel a (x ≫ f.app (op ⦋0⦌)) (y ≫ f.app (op ⦋0⦌)) := by
  obtain ⟨b, rfl, rfl, rfl⟩ := (P.rel_iff _ _ _).mp h
  refine (Q.rel_iff _ _ _).mpr ⟨b ≫ f.app (op ⦋1⦌), ?_, ?_, ?_⟩
  · rw [Category.assoc, ← NatTrans.comp_app, hf]
  · erw [Category.assoc, Category.assoc, SimplicialObject.δ_naturality]
    rfl
  · erw [Category.assoc, Category.assoc, SimplicialObject.δ_naturality]
    rfl

theorem rel_cocycle (a : T ⟶ X _⦋2⦌) {x y z : T ⟶ P.Y _⦋0⦌}
    (h : P.transition.Rel (a ≫ X.δ 2) x y) (k : P.transition.Rel (a ≫ X.δ 0) y z) :
    P.transition.Rel (a ≫ X.δ 1) x z := by
  obtain ⟨u, hu, rfl, rfl⟩ := (P.rel_iff _ _ _).mp h
  obtain ⟨v, hv, hv₁, rfl⟩ := (P.rel_iff _ _ _).mp k
  obtain ⟨w, hw, hw₂⟩ := (P.cartesian_face 2).exists_lift a u hu.symm
  have hw₀ : w ≫ P.Y.δ 0 = v := by
    apply (P.cartesian_face 1).hom_ext
    · rw [Category.assoc, ← (P.cartesian_face 0).w, ← Category.assoc, hw, hv]
    · rw [hv₁, ← hw₂, Category.assoc, Category.assoc]
      exact congrArg (w ≫ ·) (P.Y.δ_comp_δ (show (0 : Fin 2) ≤ 1 by decide)).symm
  refine (P.rel_iff _ _ _).mpr ⟨w ≫ P.Y.δ 1, ?_, ?_, ?_⟩
  · rw [Category.assoc, ← (P.cartesian_face 1).w, ← Category.assoc, hw]
  · rw [← hw₂, Category.assoc, Category.assoc]
    exact congrArg (w ≫ ·) (P.Y.δ_comp_δ_self (i := (1 : Fin 2)))
  · rw [← hw₀, Category.assoc, Category.assoc]
    exact congrArg (w ≫ ·) (P.Y.δ_comp_δ_self (i := (0 : Fin 2))).symm

/-- The face data carried by a principal fibration. -/
def descent : PrincipalDescent G X where
  toFaceTransition := P.transition
  principal := P.principal
  equivariant h g := P.rel_map (Q := P) (P.act g) (P.over g) h
  cocycle a := P.rel_cocycle a

/-- Restriction of a morphism of fibrations to the vertex scheme. -/
def descentMap {Q : PrincipalFibration G X} (f : P.toRightSpace.Iso Q.toRightSpace) :
    PrincipalDescent.Hom P.descent Q.descent where
  e := f.e.app (op ⦋0⦌)
  over := congrArg (·.app (op ⦋0⦌)) f.over
  equivariant g := congrArg (·.app (op ⦋0⦌)) (f.equivariant g)
  rel h := P.rel_map f.e.hom f.over h

/-- Restriction to descent data over the zero-, one- and two-simplices. -/
def restrict (G : Type u) [Group G] (X : SimplicialObject Scheme.{u}) :
    PrincipalFibration G X ⥤ PrincipalDescent G X where
  obj := descent
  map {P Q} f := P.descentMap (Q := Q) f
  map_id _ := PrincipalDescent.Hom.ext rfl
  map_comp _ _ := PrincipalDescent.Hom.ext rfl

end PrincipalFibration

end EtaleHomotopy
