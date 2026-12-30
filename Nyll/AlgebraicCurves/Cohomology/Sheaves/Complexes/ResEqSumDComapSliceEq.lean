/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Logic.Function.Defs
public import Mathlib.Order.Lattice
public import Mathlib.Tactic.Choose
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.BoxZigzag
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.ResEqSumBoxZigzag
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.StripResSubEqSum
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.AppStripEqSum
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.StripEqSum

/-! # Restriction and the differential on Čech slices -/

public section

open CategoryTheory CategoryTheory.Limits
universe u

namespace AlgebraicGeometry.OModulePresheaf

/-- Choose primitives simultaneously before selecting the charts used for descent. -/
theorem exists_slice_primitives
    {k : Type u} [Field k] {X Y P : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [QuasiCompact fX] [IsSeparated fX] [QuasiCompact fY] [IsSeparated fY]
    (hX : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appTop).hom)
    (x₀ : Spec (CommRingCat.of k) ⟶ X) (hx₀ : x₀ ≫ fX = 𝟙 _)
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
    (iY : Y ⟶ P) [IsClosedImmersion iY] (hiY₁ : iY ≫ p₁ = fY ≫ x₀) (hiY₂ : iY ≫ p₂ = 𝟙 Y)
    (𝒲 : P.OrderedAffineCover)
    (c : (OModulePresheaf.unit (p₁ ≫ fX)).cochain 𝒲 1)
    (hc : (OModulePresheaf.unit (p₁ ≫ fX)).d 𝒲 1 c = 0)
    (hcY : ∃ b : (OModulePresheaf.unit fY).cochain (𝒲.preimage iY) 0,
      (OModulePresheaf.unit fY).d (𝒲.preimage iY) 0 b = fun s =>
        (Y.presheaf.map (homOfLE ((𝒲.preimage_inter iY s).le)).op).hom ((iY.app (𝒲.inter s)).hom
          (c s))) :
    ∃ β : ∀ U : X.affineOpens, ∀ t : 𝒲.Idx 0, Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U.val),
      ∀ (U : X.affineOpens) (t : 𝒲.Idx (0 + 1)),
        (P.presheaf.map (homOfLE (inf_le_left : 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U.val ≤ 𝒲.inter t)).op).hom (c t)
          = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
              (P.presheaf.map (homOfLE (inf_le_inf_right (p₁ ⁻¹ᵁ U.val)
                (CechCochains.inter_le_omit 𝒲.U t.val j))).op).hom (β U (𝒲.face t j)) := by
  classical
  let cover := 𝒲.preimage iY
  choose boxes strips vertical horizontal closed using
    fun A : X.affineOpens =>
      exists_box_zigzag_of_d_eq_zero_of_isAffineOpen fX fY p₁ p₂ hP 𝒲 cover c hc A.val A.property
  have resolved := exists_strip_eq_sum_of_forall_isAffineOpen_of_slice_of_bijective
    fX fY hX x₀ hx₀ p₁ p₂ hP iY hiY₁ hiY₂ cover strips closed
    (fun A B inclusion => exists_strip_res_sub_eq_sum_of_box_zigzag_of_le
      fX fY p₁ p₂ hP 𝒲 cover c A.val A.property (boxes A) (strips A) (vertical A) (horizontal A)
      B.val B.property inclusion (boxes B) (strips B) (vertical B) (horizontal B))
    (fun A point => exists_app_strip_eq_sum_of_box_zigzag_of_d_comap_slice_eq
      fX fY x₀ p₁ p₂ iY hiY₁ hiY₂ 𝒲 c hcY A.val point (boxes A) (strips A)
      (vertical A) (horizontal A))
  choose primitives boundary using fun A : X.affineOpens =>
    exists_res_eq_sum_of_box_zigzag_of_exists_strip_eq_sum fX fY p₁ p₂ hP 𝒲 cover c
      A.val A.property (boxes A) (strips A) (vertical A) (horizontal A) (resolved A)
  exact ⟨primitives, boundary⟩

theorem exists_res_eq_sum_of_d_comap_slice_eq_of_isAffineOpen
    {k : Type u} [Field k] {X Y P : Scheme.{u}}
    (fX : X ⟶ Spec (CommRingCat.of k)) (fY : Y ⟶ Spec (CommRingCat.of k))
    [QuasiCompact fX] [IsSeparated fX] [QuasiCompact fY] [IsSeparated fY]
    (hX : Function.Bijective ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ fX.appTop).hom)
    (x₀ : Spec (CommRingCat.of k) ⟶ X) (hx₀ : x₀ ≫ fX = 𝟙 _)
    (p₁ : P ⟶ X) (p₂ : P ⟶ Y) (hP : IsPullback p₁ p₂ fX fY)
    (iY : Y ⟶ P) [IsClosedImmersion iY] (hiY₁ : iY ≫ p₁ = fY ≫ x₀) (hiY₂ : iY ≫ p₂ = 𝟙 Y)
    (𝒲 : P.OrderedAffineCover)
    (c : (OModulePresheaf.unit (p₁ ≫ fX)).cochain 𝒲 1)
    (hc : (OModulePresheaf.unit (p₁ ≫ fX)).d 𝒲 1 c = 0)
    (hcY : ∃ b : (OModulePresheaf.unit fY).cochain (𝒲.preimage iY) 0,
      (OModulePresheaf.unit fY).d (𝒲.preimage iY) 0 b = fun s =>
        (Y.presheaf.map (homOfLE ((𝒲.preimage_inter iY s).le)).op).hom ((iY.app (𝒲.inter s)).hom
          (c s)))
    (U : X.Opens) (hU : IsAffineOpen U) :
    ∃ β : ∀ t : 𝒲.Idx 0, Γ(P, 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U),
      ∀ t : 𝒲.Idx (0 + 1),
        (P.presheaf.map (homOfLE (inf_le_left : 𝒲.inter t ⊓ p₁ ⁻¹ᵁ U ≤ 𝒲.inter t)).op).hom (c t)
          = ∑ j : Fin (0 + 2), ((-1 : ℤ) ^ (j : ℕ)) •
              (P.presheaf.map (homOfLE (inf_le_inf_right (p₁ ⁻¹ᵁ U)
                (CechCochains.inter_le_omit 𝒲.U t.val j))).op).hom (β (𝒲.face t j)) := by
  obtain ⟨b, db⟩ := exists_slice_primitives fX fY hX x₀ hx₀ p₁ p₂ hP iY hiY₁ hiY₂ 𝒲 c hc hcY
  exact ⟨b ⟨U, hU⟩, db ⟨U, hU⟩⟩

end AlgebraicGeometry.OModulePresheaf
