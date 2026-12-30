/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.FaceData
public import Nyll.EtaleHomotopy.Fibration.PrincipalSections

/-!
# Transition labels for a principal fibration

Given a lift of each endpoint of an edge, transport is left
multiplication by a unique locally constant group element. We
record how this element behaves under composition of edges,
base change and changes of the endpoint lifts.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open Labels RightSpace

variable {G : Type u} [Group G] {X : SimplicialObject Scheme.{u}} {T U : Scheme.{u}}

namespace FaceTransition

theorem Rel.of_epi {D : FaceTransition G X} {e : T ⟶ X _⦋1⦌} {s t : T ⟶ D.Y}
    (p : U ⟶ T) [Epi p] (h : D.Rel (p ≫ e) (p ≫ s) (p ≫ t)) : D.Rel e s t := by
  have hs := h.src
  rw [Category.assoc, Category.assoc] at hs
  obtain ⟨r, hr⟩ := D.exists_tgt ((cancel_epi p).mp hs)
  rwa [← (cancel_epi p).mp ((hr.comp p).unique_tgt h)]

end FaceTransition

namespace PrincipalDescent

variable {D E : PrincipalDescent G X} {e : T ⟶ X _⦋1⦌} {s t r : T ⟶ D.Y} {a b : Labels T G}

/-- Equivariance extends to locally constant group elements. -/
theorem rel_shift (h : D.Rel e s t) (a : Labels T G) :
    D.Rel e (D.shift s a) (D.shift t a) := by
  obtain ⟨r, hr⟩ := D.exists_tgt (h.src.trans (D.shift_over s a).symm)
  suffices he : r = D.shift t a from he ▸ hr
  apply Labels.hom_ext a
  intro g
  have h₁ := hr.comp (part a g).ι
  rw [shift, part_piecewise, ← Category.assoc] at h₁
  rw [shift, part_piecewise, ← Category.assoc]
  exact h₁.unique_tgt (D.equivariant (h.comp _) g)

/-- The transition along `e` in the trivializations given by `s` and `t`
acts by left multiplication by `a`. -/
def Carries (D : PrincipalDescent G X) (e : T ⟶ X _⦋1⦌) (s t : T ⟶ D.Y) (a : Labels T G) :
    Prop := D.Rel e s (D.shift t a)

namespace Carries

theorem src (h : D.Carries e s t a) : e ≫ X.δ 1 = s ≫ D.p :=
  FaceTransition.Rel.src h

theorem tgt (h : D.Carries e s t a) : e ≫ X.δ 0 = t ≫ D.p :=
  (FaceTransition.Rel.tgt h).trans (D.shift_over t a)

theorem unique (h : D.Carries e s t a) (k : D.Carries e s t b) : a = b :=
  D.principal.free t (FaceTransition.Rel.unique_tgt h k)

theorem comp (h : D.Carries e s t a) (p : U ⟶ T) :
    D.Carries (p ≫ e) (p ≫ s) (p ≫ t) (pull p a) := by
  unfold Carries
  rw [← comp_shift]
  exact FaceTransition.Rel.comp h p

theorem of_epi (p : U ⟶ T) [Epi p] (h : D.Carries (p ≫ e) (p ≫ s) (p ≫ t) (pull p a)) :
    D.Carries e s t a := by
  apply FaceTransition.Rel.of_epi p
  rw [comp_shift]
  exact h

theorem triangle (u : T ⟶ X _⦋2⦌)
    (h : D.Carries (u ≫ X.δ 2) s t a) (k : D.Carries (u ≫ X.δ 0) t r b) :
    D.Carries (u ≫ X.δ 1) s r (b * a) := by
  unfold Carries
  rw [shift_mul]
  exact D.cocycle u h (rel_shift k a)

theorem change (h : D.Carries e s t a) (p q : Labels T G) :
    D.Carries e (D.shift s p) (D.shift t q) (q⁻¹ * a * p) := by
  unfold Carries
  rw [← shift_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, shift_mul]
  exact rel_shift h p

theorem map (h : D.Carries e s t a) (φ : Hom D E) :
    E.Carries e (s ≫ φ.e.hom) (t ≫ φ.e.hom) a := by
  unfold Carries
  rw [← shift_map (Q := E.toRightSpace) D.toRightSpace φ.e.hom φ.equivariant]
  exact φ.rel h

end Carries

theorem exists_carries (hs : e ≫ X.δ 1 = s ≫ D.p) (ht : e ≫ X.δ 0 = t ≫ D.p) :
    ∃ a, D.Carries e s t a := by
  obtain ⟨r, hr⟩ := D.exists_tgt hs
  obtain ⟨a, ha⟩ := D.principal.transitive t r (ht.symm.trans hr.tgt)
  exact ⟨a, by unfold Carries; rwa [ha]⟩

/-- The canonical transition label relative to two chosen lifts. -/
def transportLabel (D : PrincipalDescent G X) (e : T ⟶ X _⦋1⦌) (s t : T ⟶ D.Y)
    (hs : e ≫ X.δ 1 = s ≫ D.p) (ht : e ≫ X.δ 0 = t ≫ D.p) : Labels T G :=
  (exists_carries (D := D) hs ht).choose

theorem carries_transportLabel (hs : e ≫ X.δ 1 = s ≫ D.p) (ht : e ≫ X.δ 0 = t ≫ D.p) :
    D.Carries e s t (D.transportLabel e s t hs ht) :=
  (exists_carries (D := D) hs ht).choose_spec

end PrincipalDescent

end EtaleHomotopy
