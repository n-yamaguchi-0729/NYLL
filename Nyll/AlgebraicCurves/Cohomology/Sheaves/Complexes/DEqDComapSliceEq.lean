/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.DEqDComapSectionEq
public import Nyll.AlgebraicCurves.Geometry.Schemes.Sections.HomBijectiveAppPullback
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.ResEqSumDComapSliceEq

/-! # The differential on a restricted Čech slice -/

public section

open CategoryTheory CategoryTheory.Limits
universe u

namespace AlgebraicGeometry.OModulePresheaf

theorem exists_d_eq_of_d_comap_slice_eq_of_bijective_algebraMap
    {k : Type u} [Field k] {X Y P : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [QuasiCompact fX] [IsSeparated fX] [QuasiCompact fY] [IsSeparated fY]
    (hX : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appTop).hom)
    (hY : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fY.appTop).hom)
    (x₀ : Spec (CommRingCat.of k) ⟶ X) (hx₀ : x₀ ≫ fX = 𝟙 _)
    (y₀ : Spec (CommRingCat.of k) ⟶ Y) (_hy₀ : y₀ ≫ fY = 𝟙 _)
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
    (iX : X ⟶ P) [IsClosedImmersion iX] (hiX₁ : iX ≫ p₁ = 𝟙 X) (_hiX₂ : iX ≫ p₂ = fX ≫ y₀)
    (iY : Y ⟶ P) [IsClosedImmersion iY] (hiY₁ : iY ≫ p₁ = fY ≫ x₀) (hiY₂ : iY ≫ p₂ = 𝟙 Y)
    (𝒲 : P.OrderedAffineCover)
    (c : (OModulePresheaf.unit (p₁ ≫ fX)).cochain 𝒲 1)
    (hc : (OModulePresheaf.unit (p₁ ≫ fX)).d 𝒲 1 c = 0)
    (hcX : ∃ b : (OModulePresheaf.unit fX).cochain (𝒲.preimage iX) 0,
      (OModulePresheaf.unit fX).d (𝒲.preimage iX) 0 b = fun s =>
        (X.presheaf.map (homOfLE ((𝒲.preimage_inter iX s).le)).op).hom ((iX.app (𝒲.inter s)).hom
          (c s)))
    (hcY : ∃ b : (OModulePresheaf.unit fY).cochain (𝒲.preimage iY) 0,
      (OModulePresheaf.unit fY).d (𝒲.preimage iY) 0 b = fun s =>
        (Y.presheaf.map (homOfLE ((𝒲.preimage_inter iY s).le)).op).hom ((iY.app (𝒲.inter s)).hom
          (c s))) :
    ∃ b : (OModulePresheaf.unit (p₁ ≫ fX)).cochain 𝒲 0, (OModulePresheaf.unit (p₁ ≫ fX)).d 𝒲 0 b =
      c := by
  obtain ⟨b, db⟩ := exists_slice_primitives fX fY hX x₀ hx₀ p₁ p₂ hP iY hiY₁ hiY₂ 𝒲 c hc hcY
  have : IsSeparated p₁ := MorphismProperty.of_isPullback hP.flip (inferInstance : IsSeparated fY)
  have : IsSeparated (p₁ ≫ fX) := inferInstance
  refine exists_d_eq_of_d_comap_section_eq_of_forall_preimage_chart
    fX p₁ iX hiX₁ ?_ 𝒲 c hc ?_ hcX
  · intro V affine
    exact (Scheme.Hom.bijective_app_of_isPullback_of_bijective_of_isAffineOpen
      fX fY hY p₁ p₂ hP V affine).2
  · intro j
    let A : X.affineOpens := ⟨iX ⁻¹ᵁ 𝒲.U j, (𝒲.isAffineOpen j).preimage iX⟩
    exact ⟨b A, db A⟩

end AlgebraicGeometry.OModulePresheaf
