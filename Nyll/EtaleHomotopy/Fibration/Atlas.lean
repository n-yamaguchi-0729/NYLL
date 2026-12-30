/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.CoverCocycle

/-!
# The atlas of a descended discrete bundle

An effective descent of the underlying scheme gives a cartesian
chart with prescribed transition functions on the overlap. Its
kernel pair identifies precisely the pairs related by these
functions. This controls descent of arbitrary maps out of the chart.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy.CoverCocycle

open Labels Copies

variable {G : Type u} [Group G] {S U T V : Scheme.{u}} {f : U ⟶ S}
  (C : CoverCocycle G f)

/-- A realization of the discrete bundle before descending the group action. -/
structure Atlas where
  /-- The descended scheme. -/
  Y : Scheme.{u}
  /-- The map to the base. -/
  p : Y ⟶ S
  /-- The local trivialization. -/
  chart : Copies U G ⟶ Y
  /-- The local trivialization is an isomorphism over the cover. -/
  cartesian : IsPullback (fold U G) chart f p
  /-- Comparison of the two trivializations on arbitrary double overlaps. -/
  transition : ∀ {T : Scheme.{u}} (x y : T ⟶ U) (h : x ≫ f = y ≫ f) (a : Labels T G),
    into x a ≫ chart = into y (C.c x y h * a) ≫ chart

variable {C}

namespace Atlas

variable (A : C.Atlas)

@[reassoc]
theorem chart_over : A.chart ≫ A.p = fold U G ≫ f := A.cartesian.w.symm

instance [Etale f] : Etale A.chart := by
  rw [← A.cartesian.isoPullback_hom_snd]
  infer_instance

instance [Surjective f] : Surjective A.chart := by
  rw [← A.cartesian.isoPullback_hom_snd]
  infer_instance

theorem chart_injective (x : T ⟶ U) :
    Function.Injective (fun a : Labels T G => into x a ≫ A.chart) := by
  intro a b h
  have e : into x a = into x b :=
    A.cartesian.hom_ext ((into_fold x a).trans (into_fold x b).symm) h
  rw [← pull_label_into x a, e, pull_label_into]

/-- The kernel relation of the chart, in terms of the base and the label. -/
theorem kernel (x y : T ⟶ U) (a b : Labels T G) :
    into x a ≫ A.chart = into y b ≫ A.chart ↔
      ∃ h : x ≫ f = y ≫ f, C.c x y h * a = b := by
  constructor
  · intro e
    have h := congrArg (· ≫ A.p) e
    rw [Category.assoc, Category.assoc, chart_over, into_fold_assoc, into_fold_assoc] at h
    exact ⟨h, A.chart_injective y ((A.transition x y h a).symm.trans e)⟩
  · rintro ⟨h, rfl⟩
    exact A.transition _ _ _ _

/-- A map on the charts agrees with the gluing relations. -/
def Compatible (C : CoverCocycle G f) (b : Copies U G ⟶ V) : Prop :=
  ∀ {T : Scheme.{u}} (x y : T ⟶ U) (h : x ≫ f = y ≫ f) (a : Labels T G),
    into x a ≫ b = into y (C.c x y h * a) ≫ b

theorem compatible_kernel (b : Copies U G ⟶ V) (hb : Compatible C b)
    (x y : T ⟶ Copies U G) (h : x ≫ A.chart = y ≫ A.chart) : x ≫ b = y ≫ b := by
  rw [← into_fold_label x, ← into_fold_label y] at h ⊢
  obtain ⟨e, he⟩ := (A.kernel _ _ _ _).mp h
  exact (hb _ _ e _).trans (by rw [he])

variable [Etale f] [Surjective f]

/-- Descent of a map from the atlas. -/
def desc (b : Copies U G ⟶ V) (hb : Compatible C b) : A.Y ⟶ V :=
  EffectiveEpi.desc A.chart b (A.compatible_kernel b hb)

@[reassoc]
theorem chart_desc (b : Copies U G ⟶ V) (hb : Compatible C b) :
    A.chart ≫ A.desc b hb = b := EffectiveEpi.fac _ _ (A.compatible_kernel b hb)

end Atlas

/-- Forgetting the action gives an atlas with the same transition functions. -/
def Realization.atlas (R : C.Realization) : C.Atlas where
  Y := R.P.Y
  p := R.P.p
  chart := R.P.orbit R.s
  cartesian := R.trivializes
  transition x y h a := by
    rw [RightSpace.into_orbit, RightSpace.into_orbit, RightSpace.shift_mul, R.transition]

end EtaleHomotopy.CoverCocycle
