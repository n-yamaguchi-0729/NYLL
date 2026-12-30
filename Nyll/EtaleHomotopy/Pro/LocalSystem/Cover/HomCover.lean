/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Transport
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# A covering of the simplicial set associated to a local system

For a local system `L` and a fixed target `M`, label each simplex `x`
by a map out of its fiber `L(x) ⟶ M`. Restriction of labels is
precomposition with transport. This construction commutes strictly
with restriction to a simplicial set over the base.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u s

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} {A : Type s} [Category.{u} A]
  (L : LocalSystem X A) (M : A) {i j k : SimplexCategoryᵒᵖ}

/-- Simplices equipped with a map from the coefficient object to `M`. -/
abbrev Labeled (i : SimplexCategoryᵒᵖ) := Σ x : X.obj i, L.fiber x ⟶ M

/-- Restriction of a simplex and its label. -/
def restrictLabel (a : i ⟶ j) (z : L.Labeled M i) : L.Labeled M j :=
  ⟨X.map a z.1, L.transport a.unop rfl ≫ z.2⟩

theorem restrictLabel_eq (a : i ⟶ j) {x : X.obj i} {y : X.obj j} (h : X.map a x = y)
    (g : L.fiber x ⟶ M) :
    L.restrictLabel M a ⟨x, g⟩ = ⟨y, L.transport a.unop h ≫ g⟩ := by
  subst y
  rfl

theorem restrictLabel_id (z : L.Labeled M i) : L.restrictLabel M (𝟙 i) z = z := by
  obtain ⟨x, f⟩ := z
  have h : X.map (𝟙 i) x = x := by rw [X.map_id]; rfl
  erw [L.restrictLabel_eq M (𝟙 i) h, L.transport_id x h, Category.id_comp]

theorem restrictLabel_comp (a : i ⟶ j) (b : j ⟶ k) (z : L.Labeled M i) :
    L.restrictLabel M (a ≫ b) z = L.restrictLabel M b (L.restrictLabel M a z) := by
  obtain ⟨x, f⟩ := z
  have h : X.map (a ≫ b) x = X.map b (X.map a x) := by rw [X.map_comp]; rfl
  erw [L.restrictLabel_eq M (a ≫ b) h,
    L.transport_comp b.unop a.unop rfl rfl h, Category.assoc]
  rfl

/-- The simplicial set of all labels on the fibers. -/
def homCover : SSet.{u} where
  obj i := L.Labeled M i
  map a := ↾(L.restrictLabel M a)
  map_id _ := ConcreteCategory.hom_ext _ _ (L.restrictLabel_id M)
  map_comp a b := ConcreteCategory.hom_ext _ _ (L.restrictLabel_comp M a b)

/-- Forget the label. -/
def homProjection : L.homCover M ⟶ X where
  app _ := ↾Sigma.fst
  naturality _ _ _ := rfl

/-- The map of label spaces induced by a map of bases. -/
def homCoverMap (f : Y ⟶ X) : (L.pullback f).homCover M ⟶ L.homCover M where
  app i := ↾fun z ↦ ⟨f.app i z.1, z.2⟩
  naturality := by
    intro i j a
    refine ConcreteCategory.hom_ext _ _ fun ⟨y, g⟩ ↦ ?_
    have h : X.map a (f.app i y) = f.app j (Y.map a y) :=
      (ConcreteCategory.congr_hom (f.naturality a) y).symm
    exact (L.restrictLabel_eq M a h g).symm

/-- Formation of the label space commutes with arbitrary base change. -/
theorem homCover_isPullback (f : Y ⟶ X) :
    IsPullback (L.homCoverMap M f) ((L.pullback f).homProjection M)
      (L.homProjection M) f := by
  refine IsPullback.of_forall_isPullback_app fun i ↦ ?_
  refine (Types.isPullback_iff _ _ _ _).mpr ⟨rfl, ?_, ?_⟩
  · rintro ⟨y, a⟩ ⟨z, b⟩ ⟨h, e⟩
    change y = z at e
    subst z
    change (⟨f.app i y, a⟩ : L.Labeled M i) = ⟨_, b⟩ at h
    exact Sigma.ext rfl (Sigma.mk.inj h).2
  · rintro ⟨x, a⟩ y h
    change x = f.app i y at h
    subst x
    exact ⟨⟨y, a⟩, rfl, rfl⟩

end EtaleHomotopy.LocalSystem
