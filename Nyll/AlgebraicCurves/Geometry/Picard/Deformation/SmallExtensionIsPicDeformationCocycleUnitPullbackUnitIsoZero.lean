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
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackCompHomAppCompPullbackUnitIsoHom

/-! The unit bundle has zero deformation cocycle. -/

public section

open CategoryTheory
universe u

namespace AlgebraicGeometry.SmallExtension
open Scheme.Modules

section
variable {X Y Z : Scheme.{u}}

private theorem unit_along (p : Y ⟶ X) (q : Z ⟶ Y) (r : Z ⟶ X) (h : q ≫ p = r) :
    restrictTrivialisation (SheafOfModules.unit X.ringCatSheaf) p r q h (pullbackUnitIso p) =
      pullbackUnitIso r := by
  subst r
  apply Iso.ext
  change 𝟙 _ ≫ (pullbackComp q p).inv.app (SheafOfModules.unit X.ringCatSheaf) ≫
      (Scheme.Modules.pullback q).map (pullbackUnitIso p).hom ≫ (pullbackUnitIso q).hom =
    (pullbackUnitIso (q ≫ p)).hom
  have unit := pullbackComp_hom_app_comp_pullbackUnitIso_hom q p
  have cancel := congrArg ((pullbackComp q p).inv.app (SheafOfModules.unit X.ringCatSheaf) ≫ ·) unit
  erw [Iso.inv_hom_id_app_assoc (pullbackComp q p)] at cancel
  rw [Category.id_comp]
  exact cancel.symm

private theorem reverse_congr {p q : Z ⟶ X} (h : p = q) :
    (pullbackCongr h.symm).hom = (pullbackCongr h).inv := by
  cases h
  rfl

private noncomputable def unitCharts (K : X.OrderedAffineCover) :
    CechTrivialisation K (SheafOfModules.unit X.ringCatSheaf) :=
  fun j => pullbackUnitIso (K.U j).ι

private theorem unit_on_open (K : X.OrderedAffineCover) {j : K.ι} {W : X.Opens}
    (h : W ≤ K.U j) : (unitCharts K).restrict h = pullbackUnitIso W.ι :=
  unit_along _ _ _ (X.homOfLE_ι h)

private theorem unit_on_fibre (K : X.OrderedAffineCover) (g : Y ⟶ X) [IsAffineHom g]
    (j : K.ι) : (unitCharts K).comap g j =
      (Scheme.Modules.pullback ((K.preimage g).U j).ι).mapIso (pullbackUnitIso g) ≪≫
        pullbackUnitIso ((K.preimage g).U j).ι := by
  have eq := unit_along (K.U j).ι (g ∣_ K.U j) _ (morphismRestrict_ι g (K.U j))
  apply Iso.ext
  have post := congrArg (fun e => (pullbackComp (g ⁻¹ᵁ K.U j).ι g).hom.app
    (SheafOfModules.unit X.ringCatSheaf) ≫ e) (congrArg Iso.hom eq)
  unfold CechTrivialisation.comap
  simp only [Iso.trans_hom]
  exact post.trans (pullbackComp_hom_app_comp_pullbackUnitIso_hom _ _)

private theorem identity_section (W : X.Opens) {M : (W : Scheme.{u}).Modules}
    (t : M ≅ SheafOfModules.unit (W : Scheme.{u}).ringCatSheaf) :
    unitAutSection W (t.symm ≪≫ t) = 1 := by
  erw [Iso.symm_self_id]
  exact (unitAutSection_trans_and_unitAutSection_refl W).2

end

theorem isPicDeformationCocycle_unit_pullbackUnitIso_zero
    {B₁ : Type u} [CommRing B₁] {k : Type u} [Field k]
    (V : Type u) [AddCommGroup V] [Module k V] [Module B₁ V] (ι : V →ₗ[B₁] B₁)
    {X X₀ Xk : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of B₁))
    (fk : Xk ⟶ Spec (CommRingCat.of k)) (i : Xk ⟶ X) [IsAffineHom i]
    (g : X₀ ⟶ X) [IsAffineHom g] (𝒰 : X.OrderedAffineCover) :
    SmallExtension.IsPicDeformationCocycle V ι f fk i g 𝒰 (SheafOfModules.unit X.ringCatSheaf)
      (Scheme.Modules.pullbackUnitIso g) 0 := by
  have overlap (s : 𝒰.Idx 1) : (unitCharts 𝒰).transition s = 1 := by
    unfold CechTrivialisation.transition CechTrivialisation.transitionSection
    rw [unit_on_open, unit_on_open]
    exact identity_section _ _
  refine ⟨unitCharts 𝒰, 1, 1, ?_, ?_, ?_⟩
  · intro a
    exact one_mul _
  · intro a
    simp only [Pi.one_apply, map_one]
    rw [unit_on_fibre 𝒰 g a]
    exact (identity_section ((𝒰.preimage g).U a) _).symm
  · intro s
    simp only [Pi.one_apply, overlap, map_one]
    refine ⟨0, Fin.elim0, Fin.elim0, ?_, ?_⟩
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_one, sub_self]
    · intro ξ
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      rfl

end AlgebraicGeometry.SmallExtension
