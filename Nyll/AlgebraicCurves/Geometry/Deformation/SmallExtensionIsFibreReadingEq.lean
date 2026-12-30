/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import StacksFrontier.AlgebraicGeometry.BaseAdicFiltration.Basic
public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.CechObstruction
public import Nyll.SchemeTheory.Morphisms.AffineChartCoefficientTensor

/-! # Fibre readings as coordinates of a single tensor -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.SmallExtension AlgebraicGeometry.Scheme.TwoAffineOpenCover
open scoped TensorProduct

namespace AlgebraicGeometry.SmallExtension

/-- The chart comparison can be chosen independently of the section and its reading. -/
theorem readingCoordinates {B : Type u} [CommRing B] [IsLocalRing B]
    {V : Type u} [AddCommGroup V] [Module (ResidueField B) V] [Module B V]
    [IsScalarTower B (ResidueField B) V] (ι : V →ₗ[B] B)
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of B)) (g : Y ⟶ Spec (.of (ResidueField B)))
    (i : Y ⟶ X) (sq : IsPullback i g f (Spec.map (CommRingCat.ofHom (residue B))))
    (U : X.Opens) (aff : IsAffineOpen U) (W : Y.Opens) (le : W ≤ i ⁻¹ᵁ U) :
    let : Algebra B Γ(X, U) := algebraOfHom f U
    let : Algebra (ResidueField B) Γ(Y, i ⁻¹ᵁ U) := algebraOfHom g (i ⁻¹ᵁ U)
    ∃ e : ResidueField B ⊗[B] Γ(X, U) ≃ₐ[ResidueField B] Γ(Y, i ⁻¹ᵁ U),
      ∀ δ w, IsFibreReading V ι f g i U W le δ w →
        ∃ z : V ⊗[B] Γ(X, U),
          TensorProduct.lid B Γ(X, U) (ι.rTensor Γ(X, U) z) = δ ∧
          ∀ ξ : Module.Dual (ResidueField B) V, w ξ =
            (OModulePresheaf.unit g).res le (e ((ξ.restrictScalars B).rTensor Γ(X, U) z)) := by
  intro source target
  have square : IsPullback i g f (Spec.algebraMap B (ResidueField B)) := by
    change IsPullback i g f (Spec.map (CommRingCat.ofHom (algebraMap B (ResidueField B))))
    rwa [ResidueField.algebraMap_eq]
  obtain ⟨_, e, unit⟩ := exists_affineChartTensorEquiv_of_isPullback f g i square U aff _ rfl
  refine ⟨e, ?_⟩
  rintro δ w ⟨n, v, t, total, values⟩
  refine ⟨∑ j, v j ⊗ₜ[B] t j, ?_, fun ξ => ?_⟩
  · simpa only [map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul, Algebra.smul_def]
      using total
  · erw [values, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have atom : e (ξ (v j) ⊗ₜ[B] t j) = ξ (v j) • (i.app U).hom (t j) := by
      have scale : ξ (v j) ⊗ₜ[B] t j =
          ξ (v j) • ((1 : ResidueField B) ⊗ₜ[B] t j) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [scale, map_smul, unit, Scheme.Hom.appLE_eq_app]
    rw [LinearMap.rTensor_tmul, LinearMap.restrictScalars_apply, atom]
    exact (map_smul ((OModulePresheaf.unit g).res le) _ _).symm

end AlgebraicGeometry.SmallExtension

theorem _root_.AlgebraicGeometry.SmallExtension.IsFibreReading.eq_of_isFibreReading_of_flat
    {B₁ : Type u} [CommRing B₁] [IsLocalRing B₁]
    (V : Type u) [AddCommGroup V] [Module (ResidueField B₁) V] [Module B₁ V] [IsScalarTower B₁
      (ResidueField B₁) V]
    (ι : V →ₗ[B₁] B₁) (hι : Function.Injective ι)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of B₁)) [Flat f]
    {Xk : Scheme.{u}} (fk : Xk ⟶ Spec (CommRingCat.of (ResidueField B₁))) (i : Xk ⟶ X)
    (hi : IsPullback i fk f (Spec.map (CommRingCat.ofHom (residue B₁))))
    (U : X.Opens) (hU : IsAffineOpen U) (W : Xk.Opens) (hW : W ≤ i ⁻¹ᵁ U) (δ : Γ(X, U))
    (w w' : Module.Dual (ResidueField B₁) V →ₗ[ResidueField B₁] (OModulePresheaf.unit fk).obj W)
    (hw : IsFibreReading V ι f fk i U W hW δ w) (hw' : IsFibreReading V ι f fk i U W hW δ w') :
    w = w' := by
  let : Algebra B₁ Γ(X, U) := algebraOfHom f U
  have : Module.Flat B₁ Γ(X, U) := Stacks.BaseAdicFiltration.flat_sections_of_flat f ⟨U, hU⟩
  obtain ⟨e, coordinates⟩ := readingCoordinates ι f fk i hi U hU W hW
  obtain ⟨a, ha, readA⟩ := coordinates δ w hw
  obtain ⟨b, hb, readB⟩ := coordinates δ w' hw'
  have same : a = b := Module.Flat.rTensor_preserves_injective_linearMap ι hι
    ((TensorProduct.lid B₁ Γ(X, U)).injective (ha.trans hb.symm))
  subst b
  exact LinearMap.ext fun ξ => (readA ξ).trans (readB ξ).symm
