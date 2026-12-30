/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.NatIso
public import Mathlib.CategoryTheory.NatTrans
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.CechObstruction

/-! Transport of Picard deformation cocycles along isomorphisms. -/

public section

open CategoryTheory
universe u

namespace AlgebraicGeometry.SmallExtension
open Scheme.Modules

private theorem reframe {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C ⥤ D) (G : D ⥤ E) {H : C ⥤ E} (α : H ⟶ F ⋙ G)
    {A B : C} {U : D} {W : E} (e : A ≅ B) (t : F.obj B ≅ U) (q : G.obj U ≅ W) :
    α.app A ≫ G.map (F.map e.hom ≫ t.hom) ≫ q.hom =
      H.map e.hom ≫ α.app B ≫ G.map t.hom ≫ q.hom := by
  rw [G.map_comp_assoc]
  exact (α.naturality_assoc e.hom (G.map t.hom ≫ q.hom)).symm

private theorem cancel_frame {C : Type*} [Category C] {A B U : C}
    (e : A ≅ B) (x y : B ≅ U) :
    (e ≪≫ x).symm ≪≫ (e ≪≫ y) = x.symm ≪≫ y := by
  apply Iso.ext
  change (x.inv ≫ e.inv) ≫ e.hom ≫ y.hom = x.inv ≫ y.hom
  rw [Category.assoc, e.inv_hom_id_assoc]

section
variable {X : Scheme.{u}} {K : X.OrderedAffineCover} {A B : X.Modules}

private noncomputable def reindex (e : A ≅ B) (t : CechTrivialisation K B) :
    CechTrivialisation K A := fun j => (Scheme.Modules.pullback (K.U j).ι).mapIso e ≪≫ t j

private theorem restrict_reindex (e : A ≅ B) (t : CechTrivialisation K B)
    {j : K.ι} {U : X.Opens} (h : U ≤ K.U j) :
    (reindex e t).restrict h = (Scheme.Modules.pullback U.ι).mapIso e ≪≫ t.restrict h := by
  have eq := reframe (Scheme.Modules.pullback (K.U j).ι) (Scheme.Modules.pullback (X.homOfLE h))
    ((pullbackCongr (X.homOfLE_ι h)).inv ≫ (pullbackComp (X.homOfLE h) (K.U j).ι).inv)
    e (t j) (pullbackUnitIso (X.homOfLE h))
  simp only [NatTrans.comp_app, Category.assoc] at eq
  exact Iso.ext eq

private theorem comap_reindex (e : A ≅ B) (t : CechTrivialisation K B)
    {Y : Scheme.{u}} (g : Y ⟶ X) [IsAffineHom g] (j : K.ι) :
    (reindex e t).comap g j =
      (Scheme.Modules.pullback ((K.preimage g).U j).ι).mapIso
        ((Scheme.Modules.pullback g).mapIso e) ≪≫ t.comap g j := by
  have eq := reframe (Scheme.Modules.pullback (K.U j).ι) (Scheme.Modules.pullback (g ∣_ K.U j))
    ((pullbackComp (g ⁻¹ᵁ K.U j).ι g).hom ≫
      (pullbackCongr (morphismRestrict_ι g (K.U j)).symm).hom ≫
      (pullbackComp (g ∣_ K.U j) (K.U j).ι).inv)
    e (t j) (pullbackUnitIso (g ∣_ K.U j))
  simp only [NatTrans.comp_app, Category.assoc] at eq
  exact Iso.ext eq

end

private theorem compare_frames {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B U : C} {W : D} (e : A ≅ B) (p : B ≅ U)
    (x : F.obj B ≅ W) (q : F.obj U ≅ W) :
    (F.mapIso e ≪≫ x).symm ≪≫ F.mapIso (e ≪≫ p) ≪≫ q =
      x.symm ≪≫ F.mapIso p ≪≫ q := by
  have factor : F.mapIso (e ≪≫ p) ≪≫ q = F.mapIso e ≪≫ F.mapIso p ≪≫ q :=
    Iso.ext (F.map_comp_assoc e.hom p.hom q.hom)
  rw [factor, cancel_frame]

theorem isPicDeformationCocycle_of_iso
    {B₁ : Type u} [CommRing B₁] {k : Type u} [Field k]
    (V : Type u) [AddCommGroup V] [Module k V] [Module B₁ V] (ι : V →ₗ[B₁] B₁)
    {X X₀ Xk : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of B₁))
    (fk : Xk ⟶ Spec (CommRingCat.of k)) (i : Xk ⟶ X) [IsAffineHom i]
    (g : X₀ ⟶ X) [IsAffineHom g]
    (𝒰 : X.OrderedAffineCover)
    {M M' : X.Modules} (e : M ≅ M')
    (φ₀ : (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit X₀.ringCatSheaf)
    (w : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).cochain (𝒰.preimage i) 1)
    (hw : SmallExtension.IsPicDeformationCocycle V ι f fk i g 𝒰 M φ₀ w) :
    SmallExtension.IsPicDeformationCocycle V ι f fk i g 𝒰 M'
      ((Scheme.Modules.pullback g).mapIso e.symm ≪≫ φ₀) w := by
  obtain ⟨t, a, b, units, reduction, reading⟩ := hw
  refine ⟨reindex e.symm t, a, b, units, ?_, ?_⟩
  · intro j
    rw [comap_reindex]
    erw [compare_frames]
    exact reduction j
  · intro s
    have same : (reindex e.symm t).transition s = t.transition s := by
      unfold CechTrivialisation.transition CechTrivialisation.transitionSection
      rw [restrict_reindex, restrict_reindex]
      erw [cancel_frame]
    rw [same]
    exact reading s

end AlgebraicGeometry.SmallExtension
