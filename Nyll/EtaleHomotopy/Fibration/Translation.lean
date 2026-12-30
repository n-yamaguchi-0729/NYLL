/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.Principal
public import Nyll.EtaleHomotopy.Fibration.Labels

/-!
# Translation of generalized points

A discrete right action induces right actions by the groups of
locally constant functions on test schemes. A section trivializes
the action precisely when all the resulting actions over its
domain are simply transitive with that section as origin.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy.RightSpace

open Labels

variable {G : Type u} [Group G] {S T U V : Scheme.{u}} (P : RightSpace G S)

/-- Right translate a generalized point by a locally constant function. -/
def shift (x : T ⟶ P.Y) (a : Labels T G) : T ⟶ P.Y := piecewise a fun g => x ≫ P.act g

theorem shift_const (x : T ⟶ P.Y) (g : G) :
    P.shift x (LocallyConstant.const _ g) = x ≫ P.act g := piecewise_const _ _

@[simp]
theorem shift_one (x : T ⟶ P.Y) : P.shift x 1 = x := by
  change P.shift x (LocallyConstant.const _ 1) = _
  rw [shift_const, P.one, Category.comp_id]

@[reassoc (attr := simp)]
theorem shift_over (x : T ⟶ P.Y) (a : Labels T G) : P.shift x a ≫ P.p = x ≫ P.p := by
  apply Labels.hom_ext a
  intro g
  rw [shift, part_piecewise_assoc, Category.assoc, P.over]

theorem comp_shift (f : U ⟶ T) (x : T ⟶ P.Y) (a : Labels T G) :
    f ≫ P.shift x a = P.shift (f ≫ x) (pull f a) := by
  rw [shift, shift, comp_piecewise]
  simp only [Category.assoc]

theorem shift_act (x : T ⟶ P.Y) (a : Labels T G) (g : G) :
    P.shift x a ≫ P.act g = P.shift x (a * LocallyConstant.const _ g) := by
  apply Labels.hom_ext a
  intro i
  rw [← Category.assoc, comp_shift, pull_part, shift_const, comp_shift, pull_mul, pull_part]
  change _ = P.shift _ (LocallyConstant.const _ (i * g))
  rw [shift_const, P.mul, Category.assoc]

theorem shift_mul (x : T ⟶ P.Y) (a b : Labels T G) :
    P.shift x (a * b) = P.shift (P.shift x a) b := by
  apply Labels.hom_ext b
  intro i
  rw [comp_shift, pull_mul, pull_part, comp_shift, pull_part, shift_const, comp_shift, shift_act]

@[simp]
theorem shift_inv (x : T ⟶ P.Y) (a : Labels T G) :
    P.shift (P.shift x a) a⁻¹ = x := by rw [← shift_mul, mul_inv_cancel, shift_one]

@[simp]
theorem shift_inv' (x : T ⟶ P.Y) (a : Labels T G) :
    P.shift (P.shift x a⁻¹) a = x := by rw [← shift_mul, inv_mul_cancel, shift_one]

theorem shift_map {Q : RightSpace G S} (f : P.Y ⟶ Q.Y)
    (hf : ∀ g, P.act g ≫ f = f ≫ Q.act g) (x : T ⟶ P.Y) (a : Labels T G) :
    P.shift x a ≫ f = Q.shift (x ≫ f) a := by
  rw [shift, shift, piecewise_comp]
  simp only [Category.assoc, hf]

/-- The orbit map of a generalized point. -/
abbrev orbit (s : U ⟶ P.Y) : Copies U G ⟶ P.Y := Copies.desc fun g => s ≫ P.act g

theorem into_orbit (x : T ⟶ U) (a : Labels T G) (s : U ⟶ P.Y) :
    Copies.into x a ≫ P.orbit s = P.shift (x ≫ s) a := by
  rw [Copies.into, piecewise_comp, shift]
  simp only [orbit, Copies.desc, Copies.ι, Category.assoc, Sigma.ι_comp_desc]

variable {P} {f : U ⟶ S} {s : U ⟶ P.Y}

theorem Trivializes.existsUnique (h : P.Trivializes f s) (x : T ⟶ U)
    (y : T ⟶ P.Y) (hy : x ≫ f = y ≫ P.p) :
    ∃! a : Labels T G, P.shift (x ≫ s) a = y := by
  unfold Trivializes at h
  obtain ⟨b, hb, rfl⟩ := h.exists_lift x y hy
  let a := pull b (Copies.label U G)
  have ha : Copies.into x a = b := by
    rw [← hb]
    exact Copies.into_fold_label _
  refine ⟨a, ?_, ?_⟩
  · dsimp only
    rw [← into_orbit, ha]
  · intro c hc
    have e : Copies.into x c = b := h.hom_ext ((Copies.into_fold _ _).trans hb.symm)
      ((P.into_orbit _ _ _).trans hc)
    rw [← Copies.pull_label_into x c, e]

theorem Trivializes.free (h : P.Trivializes f s) (x : T ⟶ U) :
    Function.Injective (P.shift (x ≫ s)) := by
  intro a b e
  exact (h.existsUnique x _ (by rw [shift_over, Category.assoc, h.over])).unique e rfl

/-- Simple transitivity on all pullbacks of a section characterizes trivializations. -/
theorem trivializes_iff :
    P.Trivializes f s ↔ s ≫ P.p = f ∧
      ∀ {T : Scheme.{u}} (x : T ⟶ U) (y : T ⟶ P.Y), x ≫ f = y ≫ P.p →
        ∃! a : Labels T G, P.shift (x ≫ s) a = y := by
  refine ⟨fun h => ⟨h.over, fun x y => h.existsUnique x y⟩, ?_⟩
  rintro ⟨h, e⟩
  refine IsPullback.mk' ?_ ?_ ?_
  · apply Copies.hom_ext
    intro g
    rw [Copies.ι_fold_assoc, Copies.ι, Copies.desc, Sigma.ι_comp_desc_assoc,
      Category.assoc, P.over, h]
  · intro T a b hx hy
    apply Copies.into_ext hx
    apply (e (a ≫ Copies.fold U G) (a ≫ P.orbit s) ?_).unique
    · rw [← into_orbit, Copies.into_fold_label]
    · rw [← into_orbit, hx, Copies.into_fold_label]
      exact hy.symm
    · rw [Category.assoc, Category.assoc]
      apply congrArg (a ≫ ·)
      apply Copies.hom_ext
      intro g
      rw [Copies.ι_fold_assoc, orbit, Copies.ι, Copies.desc, Sigma.ι_comp_desc_assoc,
        Category.assoc, P.over, h]
  · intro T x y hy
    obtain ⟨a, ha, _⟩ := e x y hy
    exact ⟨Copies.into x a, Copies.into_fold _ _, (P.into_orbit x a s).trans ha⟩

/-- Base change of a trivializing section. -/
theorem Trivializes.comp (h : P.Trivializes f s) (g : T ⟶ U) : P.Trivializes (g ≫ f) (g ≫ s) := by
  apply trivializes_iff.mpr
  refine ⟨by rw [Category.assoc, h.over], ?_⟩
  intro V x y hy
  rw [← Category.assoc] at hy
  rw [← Category.assoc]
  exact h.existsUnique _ _ hy

/-- A translated trivialization is again a trivialization. -/
theorem Trivializes.shift (h : P.Trivializes f s) (a : Labels U G) :
    P.Trivializes f (P.shift s a) := by
  apply trivializes_iff.mpr
  refine ⟨by rw [shift_over, h.over], ?_⟩
  intro T x y hy
  rw [comp_shift]
  obtain ⟨b, hb, _⟩ := h.existsUnique x y hy
  refine ⟨(pull x a)⁻¹ * b, ?_, ?_⟩
  · dsimp only
    rw [← shift_mul, mul_inv_cancel_left, hb]
  · intro c hc
    rw [← shift_mul] at hc
    exact (eq_inv_mul_iff_mul_eq).mpr (h.free x (hc.trans hb.symm))

end EtaleHomotopy.RightSpace
