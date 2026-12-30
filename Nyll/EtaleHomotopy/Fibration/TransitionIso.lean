/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.PulledSpace
public import Nyll.EtaleHomotopy.Fibration.Transport

/-!
# Equivariant transitions and the cocycle criterion

An equivariant isomorphism of the two pulled back right spaces is a
face transition whose graph is stable under locally constant right
translations. Consequently it suffices to test its cocycle condition
in a single trivialization over a cover of the two-simplices.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.FaceTransition

open Labels RightSpace

variable {G : Type u} [Group G] {X W : SimplicialObject Scheme.{u}} {T V : Scheme.{u}}

/-- Equivariance of transport for locally constant right translations. -/
def RespectsShift (D : FaceTransition G X) : Prop :=
  ∀ {T : Scheme.{u}} {e : T ⟶ X _⦋1⦌} {s t : T ⟶ D.Y}, D.Rel e s t →
    ∀ a : Labels T G, D.Rel e (D.shift s a) (D.shift t a)

variable (P : RightSpace G (X _⦋0⦌))
  (φ : (P.pulled (X.δ 1)).Iso (P.pulled (X.δ 0)))

/-- The face transition of an equivariant isomorphism over the edge scheme. -/
def ofIso : FaceTransition G X where
  toRightSpace := P
  edge := φ.e
  edge_over := φ.over

/-- Read a transition on a pair of lifted sections. -/
theorem ofIso_rel (e : T ⟶ X _⦋1⦌) (s t : T ⟶ P.Y)
    (hs : e ≫ X.δ 1 = s ≫ P.p) (ht : e ≫ X.δ 0 = t ≫ P.p) (a : Labels T G)
    (h : P.lift (X.δ 1) e s hs ≫ φ.e.hom = (P.pulled (X.δ 0)).shift (P.lift (X.δ 0) e t ht) a) :
    (ofIso P φ).Rel e s (P.shift t a) := by
  refine ⟨P.lift (X.δ 1) e s hs, P.lift_over _ _ _ _, P.lift_down _ _ _ _, ?_⟩
  change P.lift (X.δ 1) e s hs ≫ φ.e.hom ≫ P.down (X.δ 0) = _
  rw [← Category.assoc, h, shift_down, lift_down]

theorem ofIso_respectsShift : (ofIso P φ).RespectsShift := by
  intro T e s t h a
  obtain ⟨b, rfl, rfl, rfl⟩ := h
  let Q := P.pulled (X.δ 1)
  let R := P.pulled (X.δ 0)
  refine ⟨Q.shift b a, Q.shift_over b a, P.shift_down _ b a, ?_⟩
  change Q.shift b a ≫ φ.e.hom ≫ P.down (X.δ 0) =
    P.shift (b ≫ φ.e.hom ≫ P.down (X.δ 0)) a
  erw [← Category.assoc, Q.shift_map (Q := R) _ φ.equivariant,
    P.shift_down, Category.assoc]

variable {D : FaceTransition G X}

/-- The cocycle condition at one generalized triangle follows from
the transport labels in one frame at its three vertices. -/
theorem triangle_of_labels (hp : D.IsPrincipal) (he : D.RespectsShift)
    {u : T ⟶ X _⦋2⦌} {s t r : T ⟶ D.Y} {a b c : Labels T G}
    (h₂ : D.Rel (u ≫ X.δ 2) s (D.shift t a))
    (h₀ : D.Rel (u ≫ X.δ 0) t (D.shift r b))
    (h₁ : D.Rel (u ≫ X.δ 1) s (D.shift r c)) (hc : c = b * a)
    {x y z : T ⟶ D.Y} (k₂ : D.Rel (u ≫ X.δ 2) x y) (k₀ : D.Rel (u ≫ X.δ 0) y z) :
    D.Rel (u ≫ X.δ 1) x z := by
  obtain ⟨d, rfl⟩ := hp.transitive s x (h₂.src.symm.trans k₂.src)
  obtain rfl := (he h₂ d).unique_tgt k₂
  obtain rfl := (he (he h₀ a) d).unique_tgt k₀
  rw [hc, shift_mul] at h₁
  exact he h₁ d

theorem triangle_of_labels' (hp : D.IsPrincipal) (he : D.RespectsShift)
    {u : T ⟶ X _⦋2⦌} {s₁ s₂ t₁ t₂ r₁ r₂ : T ⟶ D.Y} {a b c : Labels T G}
    (h₂ : D.Rel (u ≫ X.δ 2) s₂ (D.shift t₂ a))
    (h₀ : D.Rel (u ≫ X.δ 0) t₁ (D.shift r₂ b))
    (h₁ : D.Rel (u ≫ X.δ 1) s₁ (D.shift r₁ c)) (hc : c = b * a)
    (hs : s₁ = s₂) (ht : t₁ = t₂) (hr : r₁ = r₂)
    {x y z : T ⟶ D.Y} (k₂ : D.Rel (u ≫ X.δ 2) x y) (k₀ : D.Rel (u ≫ X.δ 0) y z) :
    D.Rel (u ≫ X.δ 1) x z := by
  subst s₂ t₂ r₂
  exact triangle_of_labels hp he h₂ h₀ h₁ hc k₂ k₀

variable (q : W ⟶ X) (s : W _⦋0⦌ ⟶ D.Y) (a : Labels (W _⦋1⦌) G)
  (h : D.Rel (q.app (op ⦋1⦌)) (W.δ 1 ≫ s) (D.shift (W.δ 0 ≫ s) a))

include h in
theorem rel_face (u : T ⟶ W _⦋2⦌) (i : Fin 3) :
    D.Rel ((u ≫ q.app (op ⦋2⦌)) ≫ X.δ i)
      (u ≫ (W.δ i ≫ W.δ 1) ≫ s)
      (D.shift (u ≫ (W.δ i ≫ W.δ 0) ≫ s) (pull u (pull (W.δ i) a))) := by
  have k := (h.comp (W.δ i)).comp u
  rw [SimplicialObject.δ_naturality, comp_shift, comp_shift] at k
  rw [Category.assoc, Category.assoc (W.δ i), Category.assoc (W.δ i)]
  exact k

include h in
theorem cocycle_local (hp : D.IsPrincipal) (he : D.RespectsShift)
    (ha : pull (W.δ (1 : Fin 3)) a = pull (W.δ 0) a * pull (W.δ 2) a)
    (u : T ⟶ W _⦋2⦌) {x y z : T ⟶ D.Y}
    (k₂ : D.Rel ((u ≫ q.app (op ⦋2⦌)) ≫ X.δ 2) x y)
    (k₀ : D.Rel ((u ≫ q.app (op ⦋2⦌)) ≫ X.δ 0) y z) :
    D.Rel ((u ≫ q.app (op ⦋2⦌)) ≫ X.δ 1) x z :=
  triangle_of_labels' hp he (rel_face q s a h u 2) (rel_face q s a h u 0)
    (rel_face q s a h u 1) (congrArg (pull u) ha)
    (congrArg (fun v => u ≫ v ≫ s) (W.δ_comp_δ_self (i := (1 : Fin 2))))
    (congrArg (fun v => u ≫ v ≫ s) (W.δ_comp_δ (show (0 : Fin 2) ≤ 1 by decide)).symm)
    (congrArg (fun v => u ≫ v ≫ s) (W.δ_comp_δ_self (i := (0 : Fin 2))).symm) k₂ k₀

/-- Test the cocycle condition in a local frame and descend it along
a covering of the two-simplices. -/
def ofFrame [Etale (q.app (op ⦋2⦌))] [Surjective (q.app (op ⦋2⦌))]
    (h : D.Rel (q.app (op ⦋1⦌)) (W.δ 1 ≫ s) (D.shift (W.δ 0 ≫ s) a))
    (hp : D.IsPrincipal) (he : D.RespectsShift)
    (ha : pull (W.δ (1 : Fin 3)) a = pull (W.δ 0) a * pull (W.δ 2) a) :
    PrincipalDescent G X where
  toFaceTransition := D
  principal := hp
  equivariant {T} {e} {x y} k g := by
    have r := he k (LocallyConstant.const _ g)
    rwa [shift_const, shift_const] at r
  cocycle {T} u {x y z} k₂ k₀ := by
    let p := pullback.fst u (q.app (op ⦋2⦌))
    let b := pullback.snd u (q.app (op ⦋2⦌))
    have hw : p ≫ u = b ≫ q.app (op ⦋2⦌) := pullback.condition
    apply Rel.of_epi p
    rw [← Category.assoc, hw]
    apply cocycle_local q s a h hp he ha b (y := p ≫ y)
    · rw [← hw, Category.assoc]
      exact k₂.comp p
    · rw [← hw, Category.assoc]
      exact k₀.comp p

end EtaleHomotopy.FaceTransition
