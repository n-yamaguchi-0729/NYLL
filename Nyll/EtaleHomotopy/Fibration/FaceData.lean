/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.Principal

/-!
# Face descent data for principal fibrations

An isomorphism between the two face pullbacks over degree one
determines a relation on generalized points. The cocycle condition
says that over each generalized two-simplex the composite of the
two short edges agrees with the long edge. This formulation avoids
making additional choices of iterated pullbacks.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- The transition isomorphism over edges, from the initial to the final vertex. -/
structure FaceTransition (G : Type u) [Group G] (X : SimplicialObject Scheme.{u})
    extends RightSpace G (X _⦋0⦌) where
  /-- The isomorphism between the two face pullbacks. -/
  edge : pullback (X.δ (1 : Fin 2)) p ≅ pullback (X.δ (0 : Fin 2)) p
  /-- The isomorphism is over the scheme of edges. -/
  edge_over : edge.hom ≫ pullback.fst _ _ = pullback.fst _ _

variable {G : Type u} [Group G] {X : SimplicialObject Scheme.{u}} {S T : Scheme.{u}}

namespace FaceTransition

variable (D : FaceTransition G X)

/-- The graph of the transition isomorphism on generalized points. -/
def Rel (a : T ⟶ X _⦋1⦌) (s t : T ⟶ D.Y) : Prop :=
  ∃ b : T ⟶ pullback (X.δ (1 : Fin 2)) D.p,
    b ≫ pullback.fst _ _ = a ∧ b ≫ pullback.snd _ _ = s ∧ b ≫ D.edge.hom ≫ pullback.snd _ _ = t

variable {D} {a : T ⟶ X _⦋1⦌} {s t r : T ⟶ D.Y}

theorem Rel.comp (h : D.Rel a s t) (f : S ⟶ T) : D.Rel (f ≫ a) (f ≫ s) (f ≫ t) := by
  obtain ⟨b, rfl, rfl, rfl⟩ := h
  exact ⟨f ≫ b, Category.assoc _ _ _, Category.assoc _ _ _, Category.assoc _ _ _⟩

theorem Rel.src (h : D.Rel a s t) : a ≫ X.δ 1 = s ≫ D.p := by
  obtain ⟨b, rfl, rfl, rfl⟩ := h
  rw [Category.assoc, pullback.condition, Category.assoc]

theorem Rel.tgt (h : D.Rel a s t) : a ≫ X.δ 0 = t ≫ D.p := by
  obtain ⟨b, rfl, rfl, rfl⟩ := h
  rw [← D.edge_over, Category.assoc, Category.assoc, Category.assoc,
    pullback.condition, Category.assoc]

theorem Rel.unique_tgt (h : D.Rel a s t) (h' : D.Rel a s r) : t = r := by
  obtain ⟨b, rfl, rfl, rfl⟩ := h
  obtain ⟨c, h₁, h₂, rfl⟩ := h'
  rw [pullback.hom_ext h₁ h₂]

theorem Rel.unique_src (h : D.Rel a s t) (h' : D.Rel a r t) : s = r := by
  obtain ⟨b, rfl, rfl, rfl⟩ := h
  obtain ⟨c, h₁, rfl, h₂⟩ := h'
  have e : c ≫ D.edge.hom = b ≫ D.edge.hom := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, D.edge_over, h₁]
    · rw [Category.assoc, Category.assoc, h₂]
  rw [(cancel_mono D.edge.hom).mp e]

theorem exists_tgt (h : a ≫ X.δ 1 = s ≫ D.p) : ∃ t, D.Rel a s t :=
  ⟨_, pullback.lift a s h, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, rfl⟩

theorem exists_src (h : a ≫ X.δ 0 = t ≫ D.p) : ∃ s, D.Rel a s t := by
  let b := pullback.lift a t h ≫ D.edge.inv
  refine ⟨b ≫ pullback.snd _ _, b, ?_, rfl, ?_⟩
  · rw [← D.edge_over]
    dsimp only [b]
    rw [Category.assoc, D.edge.inv_hom_id_assoc, pullback.lift_fst]
  · dsimp only [b]
    rw [Category.assoc, D.edge.inv_hom_id_assoc, pullback.lift_snd]

end FaceTransition

/-- Degree-zero principal fibration with equivariant transition
isomorphism satisfying the cocycle condition over degree two. -/
structure PrincipalDescent (G : Type u) [Group G] (X : SimplicialObject Scheme.{u})
    extends FaceTransition G X where
  /-- The fibration over the vertex scheme is principal. -/
  principal : toRightSpace.IsPrincipal
  /-- The transition commutes with right translation. -/
  equivariant : ∀ {T : Scheme.{u}} {a : T ⟶ X _⦋1⦌} {s t : T ⟶ Y},
    toFaceTransition.Rel a s t → ∀ g, toFaceTransition.Rel a (s ≫ act g) (t ≫ act g)
  /-- The triangle commutes on all generalized points. -/
  cocycle : ∀ {T : Scheme.{u}} (a : T ⟶ X _⦋2⦌) {s t r : T ⟶ Y},
    toFaceTransition.Rel (a ≫ X.δ 2) s t → toFaceTransition.Rel (a ≫ X.δ 0) t r →
      toFaceTransition.Rel (a ≫ X.δ 1) s r

namespace PrincipalDescent

variable {D E F : PrincipalDescent G X}

/-- A morphism of descent data is an equivariant isomorphism over the
vertex scheme commuting with the transition isomorphisms. -/
structure Hom (D E : PrincipalDescent G X)
    extends RightSpace.Iso D.toRightSpace E.toRightSpace where
  /-- The two induced maps on the face pullbacks commute with the transition. -/
  rel : ∀ {T : Scheme.{u}} {a : T ⟶ X _⦋1⦌} {s t : T ⟶ D.Y}, D.Rel a s t →
    E.Rel a (s ≫ e.hom) (t ≫ e.hom)

namespace Hom

/-- A morphism of descent data is determined by its underlying arrow. -/
@[ext]
theorem ext {a b : Hom D E} (h : a.e.hom = b.e.hom) : a = b := by
  obtain ⟨a, _⟩ := a
  obtain ⟨b, _⟩ := b
  obtain rfl : a = b := RightSpace.Iso.ext h
  rfl

/-- Identity morphism of descent data. -/
def id (D : PrincipalDescent G X) : Hom D D where
  toIso := RightSpace.Iso.refl _
  rel h := by
    change D.Rel _ (_ ≫ 𝟙 _) (_ ≫ 𝟙 _)
    rwa [Category.comp_id, Category.comp_id]

/-- Composite of morphisms of descent data. -/
def comp (a : Hom D E) (b : Hom E F) : Hom D F where
  toIso := a.toIso.trans b.toIso
  rel h := by
    change F.Rel _ (_ ≫ a.e.hom ≫ b.e.hom) (_ ≫ a.e.hom ≫ b.e.hom)
    rw [← Category.assoc, ← Category.assoc]
    exact b.rel (a.rel h)

/-- Inverse of a morphism of descent data. -/
def inv (b : Hom D E) : Hom E D where
  toIso := b.toIso.symm
  rel {T} {a} {s t} h := by
    change D.Rel a (s ≫ b.e.inv) (t ≫ b.e.inv)
    have hs : a ≫ X.δ 1 = (s ≫ b.e.inv) ≫ D.p := by
      rw [Category.assoc, ← b.over, b.e.inv_hom_id_assoc, h.src]
    obtain ⟨r, hr⟩ := D.exists_tgt hs
    have ht := b.rel hr
    rw [Category.assoc, b.e.inv_hom_id, Category.comp_id] at ht
    rw [← ht.unique_tgt h, Category.assoc, b.e.hom_inv_id, Category.comp_id]
    exact hr

end Hom

/-- The groupoid of descent data. -/
instance : Groupoid (PrincipalDescent G X) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  inv := Hom.inv
  id_comp a := Hom.ext (Category.id_comp a.e.hom)
  comp_id a := Hom.ext (Category.comp_id a.e.hom)
  assoc a b c := Hom.ext (Category.assoc a.e.hom b.e.hom c.e.hom)
  inv_comp a := Hom.ext a.e.inv_hom_id
  comp_inv a := Hom.ext a.e.hom_inv_id

end PrincipalDescent

end EtaleHomotopy
