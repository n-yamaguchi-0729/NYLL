/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-! # Density after field extension -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicCurve

universe u

private theorem sectionOverImage {X Y A B : Scheme.{u}} {g : Y ⟶ X} {t : Y ⟶ A}
    {f : X ⟶ B} {b : A ⟶ B} (square : IsPullback g t f b)
    (p : B ⟶ X) (hp : p ≫ f = 𝟙 B) (q : A ⟶ Y)
    (hq : q ≫ g = b ≫ p) (ht : q ≫ t = 𝟙 A) (y : Y) (x : B) (e : g y = p x) :
    q (t y) = y := by
  let l := pullback.fst g p
  let r := pullback.snd g p
  have commute : l ≫ g = r ≫ p := pullback.condition
  have base : (l ≫ t) ≫ b = r := by
    rw [Category.assoc, ← square.w, ← Category.assoc, commute, Category.assoc, hp,
      Category.comp_id]
  have fixed : (l ≫ t) ≫ q = l := by
    apply square.hom_ext
    · rw [Category.assoc, hq, ← Category.assoc, base, commute]
    · rw [Category.assoc, ht, Category.comp_id]
  obtain ⟨z, hz, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := p) y x e
  rw [← hz]
  exact congrArg (fun i : pullback g p ⟶ Y => i z) fixed

theorem AlgebraicCurve.CurveModel.dense_range_isPullback_lift_specMap_comp_point
    {K : Type u} [Field K] [IsAlgClosed K] {L : Type u} [Field L] [Algebra K L] (M : CurveModel K L)
    (C : Type u) [Field C] (cK : K →+* C)
    {Y : Scheme.{u}} [IsIntegral Y] (g : Y ⟶ M.C) (t : Y ⟶ Spec (CommRingCat.of C))
    (hY : IsPullback g t M.toBase (Spec.map (CommRingCat.ofHom cK))) :
    Dense (Set.range fun p : {p : Spec (CommRingCat.of K) ⟶ M.C // p ≫ M.toBase = 𝟙 _} =>
      (hY.lift (Spec.map (CommRingCat.ofHom cK) ≫ p.val) (𝟙 _)
        (by rw [Category.assoc, p.property, Category.comp_id, Category.id_comp])).base
        (IsLocalRing.closedPoint C)) := by
  have : UniversallyOpen g := MorphismProperty.of_isPullback hY.flip inferInstance
  have : JacobsonSpace M.C := LocallyOfFiniteType.jacobsonSpace M.toBase
  have closed : Dense (closedPoints M.C) := dense_iff_closure_eq.mpr closure_closedPoints
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨_, ⟨y, hy, rfl⟩, hx⟩ :=
    closed.inter_open_nonempty _ (g.isOpenMap U hU) (hne.image g)
  let p := pointOfClosedPoint M.toBase (g y) hx
  have hp : p ≫ M.toBase = 𝟙 _ := pointOfClosedPoint_comp M.toBase (g y) hx
  refine ⟨y, hy, ⟨p, hp⟩, ?_⟩
  let b := Spec.map (CommRingCat.ofHom cK)
  let q := hY.lift (b ≫ p) (𝟙 _) (by rw [Category.assoc, hp, Category.comp_id, Category.id_comp])
  change q (IsLocalRing.closedPoint C) = y
  rw [show IsLocalRing.closedPoint C = t y from Subsingleton.elim _ _]
  exact sectionOverImage hY p hp q (hY.lift_fst _ _ _) (hY.lift_snd _ _ _) y
    (IsLocalRing.closedPoint K) (pointOfClosedPoint_apply M.toBase (g y) hx _).symm
