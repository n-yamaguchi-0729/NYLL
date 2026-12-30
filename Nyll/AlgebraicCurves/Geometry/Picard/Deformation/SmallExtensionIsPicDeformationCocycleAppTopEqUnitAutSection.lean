/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.CechObstruction
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.UnitAutSectionTransUnitAutSectionRefl
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.UnitAutSectionPullbackUnitIsoConjOpensIEqAppOne

/-! Comparison of deformation cocycles via a scalar on the special fibre. -/

public section

open CategoryTheory
universe u

namespace AlgebraicGeometry.SmallExtension
open Scheme.Modules

open Opposite

private theorem frame_ratio {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B : C} {U : D} (p r : A ≅ B) (t : F.obj A ≅ U) (q : F.obj B ≅ U) :
    t.symm ≪≫ F.mapIso r ≪≫ q =
      (t.symm ≪≫ F.mapIso p ≪≫ q) ≪≫ (q.symm ≪≫ F.mapIso (p.symm ≪≫ r) ≪≫ q) := by
  apply Iso.ext
  change t.inv ≫ F.map r.hom ≫ q.hom =
    (t.inv ≫ F.map p.hom ≫ q.hom) ≫ q.inv ≫ F.map (p.inv ≫ r.hom) ≫ q.hom
  rw [Category.assoc, Category.assoc, q.hom_inv_id_assoc, ← F.map_comp_assoc,
    p.hom_inv_id_assoc]

private theorem from_top {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) (a : Γ(X, ⊤)) :
    (X.presheaf.map (homOfLE h).op).hom
      ((X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom a) =
    (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom a := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]

private theorem remove_ratio {R : Type*} [CommRing R] (t a b : R) {v w : R}
    (h : w * v = 1) : t * (a * v) * (b * w) = t * a * b := by
  rw [← mul_assoc t a v, mul_mul_mul_comm (t * a) v b w, mul_comm v w, h, mul_one]

theorem isPicDeformationCocycle_of_appTop_eq_unitAutSection
    {B₁ : Type u} [CommRing B₁] {k : Type u} [Field k]
    (V : Type u) [AddCommGroup V] [Module k V] [Module B₁ V] (ι : V →ₗ[B₁] B₁)
    {X X₀ Xk : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of B₁))
    (fk : Xk ⟶ Spec (CommRingCat.of k)) (i : Xk ⟶ X) [IsAffineHom i]
    (g : X₀ ⟶ X) [IsAffineHom g]
    (𝒰 : X.OrderedAffineCover)
    (M : X.Modules)
    (φ₀ φ₀' : (Scheme.Modules.pullback g).obj M ≅ SheafOfModules.unit X₀.ringCatSheaf)
    (u u' : Γ(X, ⊤)) (huu' : u * u' = 1)
    (hu : g.appTop.hom u =
      Scheme.Modules.unitAutSection ⊤
        ((Scheme.Modules.pullbackUnitIso (⊤ : X₀.Opens).ι).symm ≪≫
          (Scheme.Modules.pullback (⊤ : X₀.Opens).ι).mapIso (φ₀.symm ≪≫ φ₀') ≪≫
          Scheme.Modules.pullbackUnitIso (⊤ : X₀.Opens).ι))
    (w : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).cochain (𝒰.preimage i) 1)
    (hw : SmallExtension.IsPicDeformationCocycle V ι f fk i g 𝒰 M φ₀ w) :
    SmallExtension.IsPicDeformationCocycle V ι f fk i g 𝒰 M φ₀' w := by
  obtain ⟨t, a, b, inverse, special, coefficients⟩ := hw
  let res (U : X.Opens) := (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
  refine ⟨t, fun j => a j * res (𝒰.U j) u, fun j => b j * res (𝒰.U j) u', ?_, ?_, ?_⟩
  · intro j
    rw [mul_mul_mul_comm, inverse, ← map_mul, huu', map_one, one_mul]
  · intro j
    let W := g ⁻¹ᵁ 𝒰.U j
    let ψ := φ₀.symm ≪≫ φ₀'
    have scalar : (g.app (𝒰.U j)).hom (res (𝒰.U j) u) =
        (ψ.hom.val.app (op W)).hom (1 : X₀.presheaf.obj (op W)) := by
      have nat := congrArg (fun f : Γ(X, ⊤) ⟶ Γ(X₀, W) => f.hom u)
        (g.naturality (homOfLE (le_top : 𝒰.U j ≤ ⊤)).op)
      refine Eq.trans (show (g.app (𝒰.U j)).hom (res (𝒰.U j) u) =
        (X₀.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom (g.appTop.hom u) from nat) ?_
      erw [hu, unitAutSection_pullbackUnitIso_conj_opensI_eq_app_one]
      have natural := PresheafOfModules.naturality_apply ψ.hom.val
        (homOfLE (le_top : W ≤ ⊤)).op (1 : X₀.presheaf.obj (op ⊤))
      erw [PresheafOfModules.unit_map_one] at natural
      exact natural.symm
    rw [map_mul, special, scalar]
    refine Eq.trans ?_ (congrArg (unitAutSection W) (frame_ratio
      (Scheme.Modules.pullback W.ι) φ₀ φ₀'
      (t.comap g j) (pullbackUnitIso W.ι))).symm
    refine Eq.trans ?_ (unitAutSection_trans W _ _).symm
    exact congrArg (fun r : Γ(X₀, W) =>
      unitAutSection W ((t.comap g j).symm ≪≫
        (Scheme.Modules.pullback W.ι).mapIso φ₀ ≪≫ pullbackUnitIso W.ι) * r)
      (unitAutSection_pullbackUnitIso_conj_opensI_eq_app_one W ψ).symm
  · intro s
    have paired : res (𝒰.inter s) u * res (𝒰.inter s) u' = 1 := by
      rw [← map_mul, huu', map_one]
    simp only [res, map_mul, from_top]
    rw [remove_ratio _ _ _ paired]
    exact coefficients s

end AlgebraicGeometry.SmallExtension
