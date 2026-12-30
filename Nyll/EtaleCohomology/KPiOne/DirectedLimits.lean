/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.KPiOne.Restriction

/-!
# Continuity on inverse limits of affine schemes

Use both parts of continuity. A class which dies on the limit dies at a
stage. For finite constant coefficients every class on the limit comes
from a stage, so covers killing individual classes pass to the limit.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
open Stacks.EtaleCohomology

universe u

namespace AlgebraicGeometry.EtaleKPiOne

attribute [local instance] isGrothendieckAbelian_sheaf_smallEtale_objectUniverse

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]

/-- A class on an auxiliary scheme which dies on the limit of a directed
affine system already dies on some stage. -/
theorem exists_vanishesOn_stage (D : I ⥤ CommRingCat.{u}) (c : Cocone D) (hc : IsColimit c)
    (i₀ : I) {X : Scheme.{u}} (a : Spec (D.obj i₀) ⟶ X)
    {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}} {q : ℕ}
    (x : Sheaf.H.{u + 1} F q) (h : VanishesOn x (Spec.map (c.ι.app i₀) ≫ a)) :
    ∃ (i : I) (hi : i₀ ≤ i), VanishesOn x (Spec.map (D.map (homOfLE hi)) ≫ a) := by
  let T := D.op ⋙ Scheme.Spec
  let t : Cone T := Scheme.Spec.mapCone c.op
  have ht : IsLimit t := isLimitOfPreserves Scheme.Spec hc.op
  have : ∀ i, IsAffine (T.obj i) := fun i ↦ inferInstanceAs (IsAffine (Spec (D.obj i.unop)))
  have : ∀ {i j} (f : i ⟶ j), IsAffineHom (T.map f) := fun {_ _} _ ↦ inferInstance
  obtain ⟨i, hi, hv⟩ := LimitSiteBridge.exists_le_restriction_eq_zero T t ht i₀ _ q
    (etaleCohomologyRestrictionMap.{u, 0, u + 1} a F q x)
    ((vanishesOn_restriction_iff _).mpr h)
  exact ⟨i, hi, (vanishesOn_restriction_iff _).mp hv⟩

private lemma killed_of_limit (D : Iᵒᵖ ⥤ Scheme.{u})
    [∀ {i j} (a : i ⟶ j), IsAffineHom (D.map a)] [∀ i, IsAffine (D.obj i)]
    (c : Cone D) (hc : IsLimit c) (i₀ : I)
    (hs : ∀ i, KillsFiniteConstants (D.obj i))
    (M : AddCommGrpCat.{u + 1}) [Finite M]
    (G : Sheaf (D.obj (op i₀)).smallEtaleTopology AddCommGrpCat.{u + 1})
    (e : G ≅ (constantSheaf _ AddCommGrpCat.{u + 1}).obj M)
    (q : ℕ) (hq : 0 < q)
    (x : Sheaf.H.{u + 1} ((etaleAbelianInverseImage.{u, 0} (c.π.app (op i₀))).obj G) q) :
    KilledByFiniteEtale x := by
  obtain ⟨i, hi, y, hy⟩ := LimitSiteBridge.exists_le_restriction_eq D c hc i₀ G q x
  have hk := hs (op i) M _ (constantIso (D.map (homOfLE hi).op) e) q hq y
  obtain ⟨Z, b, hb, he, hs', hv⟩ := hk.restrict (c.π.app (op i))
  refine ⟨Z, b, hb, he, hs', ?_⟩
  rw [← hy]
  exact (vanishesOn_comp_iso_iff _ _ _).mpr hv

/-- The condition for finite constant coefficients is preserved by
directed inverse limits of affine schemes. -/
theorem killsFiniteConstants_colimit (D : I ⥤ CommRingCat.{u}) (c : Cocone D)
    (hc : IsColimit c) (hs : ∀ i, KillsFiniteConstants (Spec (D.obj i))) :
    KillsFiniteConstants (Spec c.pt) := by
  let T := D.op ⋙ Scheme.Spec
  let t : Cone T := Scheme.Spec.mapCone c.op
  have ht : IsLimit t := isLimitOfPreserves Scheme.Spec hc.op
  have : ∀ i, IsAffine (T.obj i) := fun i ↦ inferInstanceAs (IsAffine (Spec (D.obj i.unop)))
  have : ∀ {i j} (f : i ⟶ j), IsAffineHom (T.map f) := fun {_ _} _ ↦ inferInstance
  intro M _ F e q hq x
  let i₀ := Classical.arbitrary I
  let G := (constantSheaf (T.obj (op i₀)).smallEtaleTopology AddCommGrpCat.{u + 1}).obj M
  let e' := e ≪≫ (etaleAbelianInverseImageConstantIso.{u, 0} (t.π.app (op i₀))).symm.app M
  exact KilledByFiniteEtale.of_comp_iso e'.hom
    (killed_of_limit T t ht i₀ (fun i ↦ hs i.unop) M G (Iso.refl _) q hq _)

end AlgebraicGeometry.EtaleKPiOne
