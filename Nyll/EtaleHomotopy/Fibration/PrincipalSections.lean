/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.Translation
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Sections of principal fibrations over schemes

Locally constant functions descend along an effective epimorphism,
by their description as maps into copies. It follows that every
section of a principal fibration trivializes it. In particular the
difference between two sections is a unique locally constant function.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

open Labels

variable {G : Type u} {S T U V : Scheme.{u}}

/-- Descent of locally constant labels, without any finiteness assumption. -/
theorem Labels.exists_of_compatible (f : U ⟶ S) [EffectiveEpi f] (a : Labels U G)
    (h : ∀ {T : Scheme.{u}} (x y : T ⟶ U), x ≫ f = y ≫ f → pull x a = pull y a) :
    ∃ b : Labels S G, pull f b = a := by
  have h' : ∀ {T : Scheme.{u}} (x y : T ⟶ U), x ≫ f = y ≫ f →
      x ≫ Copies.into f a = y ≫ Copies.into f a := by
    intro T x y he
    rw [Copies.comp_into, Copies.comp_into, h x y he, he]
  refine ⟨pull (EffectiveEpi.desc f (Copies.into f a) h') (Copies.label S G), ?_⟩
  rw [← pull_comp, EffectiveEpi.fac, Copies.pull_label_into]

namespace RightSpace

variable [Group G] {P : RightSpace G S} {f : U ⟶ S} {s : U ⟶ P.Y}

theorem Trivializes.free_self (h : P.Trivializes f s) : Function.Injective (P.shift s) := by
  have h' := h.free (𝟙 U)
  rwa [Category.id_comp] at h'

theorem Trivializes.transitive (h : P.Trivializes f s) (t : U ⟶ P.Y) (ht : t ≫ P.p = f) :
    ∃ a, P.shift s a = t := by
  obtain ⟨a, ha, _⟩ := h.existsUnique (𝟙 U) t ((Category.id_comp f).trans ht.symm)
  exact ⟨a, by rwa [Category.id_comp] at ha⟩

theorem Trivializes.of_section (h : P.Trivializes f s) (t : U ⟶ P.Y) (ht : t ≫ P.p = f) :
    P.Trivializes f t := by
  obtain ⟨a, rfl⟩ := h.transitive t ht
  exact h.shift a

namespace IsPrincipal

variable (h : P.IsPrincipal)

include h in
theorem free (x : T ⟶ P.Y) : Function.Injective (P.shift x) := by
  obtain ⟨U, f, hf, hs, s, h⟩ := h
  let g := pullback.fst (x ≫ P.p) f
  let k := pullback.snd (x ≫ P.p) f
  have hk : (g ≫ x) ≫ P.p = k ≫ f := (Category.assoc _ _ _).trans pullback.condition
  have ht := (h.comp k).of_section _ hk
  intro a b hab
  apply pull_injective g
  apply ht.free_self
  rw [← comp_shift, ← comp_shift, hab]

include h in
theorem transitive (x y : T ⟶ P.Y) (he : x ≫ P.p = y ≫ P.p) :
    ∃ a : Labels T G, P.shift x a = y := by
  obtain ⟨U, f, hf, hs, s, ht⟩ := h
  let g := pullback.fst (x ≫ P.p) f
  let k := pullback.snd (x ≫ P.p) f
  have hk : (g ≫ x) ≫ P.p = k ≫ f := (Category.assoc _ _ _).trans pullback.condition
  have hl : (g ≫ y) ≫ P.p = k ≫ f := by rw [Category.assoc, ← he, ← Category.assoc, hk]
  obtain ⟨a, ha⟩ := ((ht.comp k).of_section _ hk).transitive _ hl
  have hp : P.IsPrincipal := ⟨U, f, hf, hs, s, ht⟩
  obtain ⟨b, hb⟩ := Labels.exists_of_compatible g a (by
    intro V p q e
    apply hp.free (p ≫ g ≫ x)
    rw [← comp_shift, ha]
    conv_rhs => rw [← Category.assoc, e, Category.assoc, ← comp_shift, ha]
    rw [← Category.assoc, ← Category.assoc, e])
  refine ⟨b, (cancel_epi g).mp ?_⟩
  rw [comp_shift, hb, ha]

include h in
theorem trivializes (x : T ⟶ P.Y) {p : T ⟶ S} (hx : x ≫ P.p = p) : P.Trivializes p x := by
  refine trivializes_iff.mpr ⟨hx, ?_⟩
  intro U a y hy
  obtain ⟨b, hb⟩ := h.transitive (a ≫ x) y (by rw [Category.assoc, hx, hy])
  exact ⟨b, hb, fun c hc => h.free _ (hc.trans hb.symm)⟩

end IsPrincipal

/-- The unique change of section, oriented from the first section to the second. -/
def difference (h : P.IsPrincipal) (x y : T ⟶ P.Y) (he : x ≫ P.p = y ≫ P.p) : Labels T G :=
  (h.transitive x y he).choose

@[simp]
theorem shift_difference (h : P.IsPrincipal) (x y : T ⟶ P.Y) (he : x ≫ P.p = y ≫ P.p) :
    P.shift x (difference h x y he) = y := (h.transitive x y he).choose_spec

end RightSpace

end EtaleHomotopy
