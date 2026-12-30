/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.BaseChangeSheaf
public import Nyll.EtaleHomotopy.Comparison.BaseChangeSectionZero

/-!
# Naturality of rigid hypercover descent under base change

The stagewise pullback is a morphism of δ-functors. Its value on
global sections is the inverse image map, so universality identifies
it with pullback on étale cohomology in all degrees.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

universe u

namespace EtaleHomotopy.HRR

open SimplicialHR

variable {P : PointFamily.{u}} {X Y : P.Base} (f : Y ⟶ X)

/-- The class in degree zero represented at a stage descends by the
inverse of restriction of sections to that stage. -/
theorem ι_hypercoverCohomologyIso_zero (X : P.Base) (F : AbelianSheaf X.obj)
    (U : HRR P X.obj) :
    cohomologyι (toSimplicialHR X) F 0 U ≫ (hypercoverCohomologyIso X 0).hom.app F =
      ((ordinary X U).sectionZeroIso F).inv := by
  rw [hypercoverCohomologyIso_zero]
  exact cohomologyι_colimitZeroIso_assoc (toSimplicialHR X) F U
    ((cohomologyZeroIsoGamma X.obj).inv.app F)

private theorem square_zero {C : Type*} [Category* C]
    {A B D E A' B' : C} {a : A ⟶ A'} {b : B ⟶ B'}
    {p : A ⟶ B} {p' : A' ⟶ B'} {q : D ⟶ E} {d : A' ⟶ D} {e : B' ⟶ E}
    {i : D ≅ A} {j : E ≅ B}
    (hp : a ≫ p' = p ≫ b) (hd : a ≫ d = i.inv) (he : b ≫ e = j.inv)
    (h : i.hom ≫ p = q ≫ j.hom) : a ≫ p' ≫ e = a ≫ d ≫ q := by
  rw [← Category.assoc, hp, Category.assoc, he, ← Category.assoc a, hd]
  apply (cancel_epi i.hom).mp
  rw [← Category.assoc, h, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.hom_inv_id_assoc]

private theorem pullCohomology_iso_zero (F : AbelianSheaf X.obj) :
    (pullCohomology f 0).app F ≫
        (hypercoverCohomologyIso Y 0).hom.app ((inverseImage f.hom).obj F) =
      (hypercoverCohomologyIso X 0).hom.app F ≫ (cohomologyPullback f.hom 0).app F := by
  apply colimit.hom_ext (F := presheafDiagram X F.obj 0)
  intro U
  let V := pull f.hom U.unop
  exact square_zero (ι_pullCohomology f F 0 U.unop)
    (ι_hypercoverCohomologyIso_zero X F U.unop)
    (ι_hypercoverCohomologyIso_zero Y ((inverseImage f.hom).obj F) V)
    ((ordinaryPullMap f U.unop).sectionZeroIso_pullback F)

private theorem square_succ {C : Type*} [Category* C]
    {A B D E A' B' D' E' : C}
    {w : A ⟶ B} {x : B ⟶ E} {y : A ⟶ D} {z : D ⟶ E}
    {w' : A' ⟶ B'} {x' : B' ⟶ E'} {y' : A' ⟶ D'} {z' : D' ⟶ E'}
    {a : A ⟶ A'} {b : B ⟶ B'} {d : D ⟶ D'} {e : E ⟶ E'}
    (hw : w ≫ b = a ≫ w') (hx : x ≫ e = b ≫ x')
    (hy : y ≫ d = a ≫ y') (hz : z ≫ e = d ≫ z') (q : w ≫ x = y ≫ z) (ha : Epi a) :
    w' ≫ x' = y' ≫ z' := by
  apply (cancel_epi a).mp
  rw [← Category.assoc, ← hw, Category.assoc, ← hx, ← Category.assoc a, ← hy,
    Category.assoc, ← hz, ← Category.assoc, q, Category.assoc]

/-- Pullback computed on the rigid stages is the ordinary étale cohomology map. -/
@[reassoc]
theorem pullCohomology_iso (F : AbelianSheaf X.obj) (n : ℕ) :
    (pullCohomology f n).app F ≫
        (hypercoverCohomologyIso Y n).hom.app ((inverseImage f.hom).obj F) =
      (hypercoverCohomologyIso X n).hom.app F ≫ (cohomologyPullback f.hom n).app F := by
  induction n generalizing F with
  | zero => exact pullCohomology_iso_zero f F
  | succ n ih =>
    let a : (hypercoverDelta X).Effacement F n :=
      ⟨Injective.under F, Injective.ι F, (cohomologyAlong_isZero
        (toSimplicialHR X) (Injective.under F) n).eq_of_tgt _ _⟩
    let h := a.sc_shortExact
    exact square_succ (pullCohomology_δ f h n)
      (hypercoverCohomologyIso_δ Y (h.map_of_exact (inverseImage f.hom)) n)
      (hypercoverCohomologyIso_δ X h n) (cohomologyPullback_δ f.hom h n) (ih a.sc.X₃)
      a.epi_δ

end EtaleHomotopy.HRR
