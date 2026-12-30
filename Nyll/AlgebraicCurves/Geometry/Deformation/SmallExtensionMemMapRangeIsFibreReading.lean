/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Ideal.BigOperators
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.CechObstruction
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech

/-! # Reading the fibre over a small extension -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.SmallExtension AlgebraicGeometry.Scheme.TwoAffineOpenCover

namespace AlgebraicGeometry.SmallExtension

theorem exists_mem_map_range_and_isFibreReading_of_isAffineOpen
    {B₁ : Type u} [CommRing B₁] [IsLocalRing B₁]
    (V : Type u) [AddCommGroup V] [Module (ResidueField B₁) V] [Module.Finite (ResidueField B₁) V]
    [Module B₁ V] [IsScalarTower B₁ (ResidueField B₁) V] (ι : V →ₗ[B₁] B₁)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of B₁))
    {Xk : Scheme.{u}} (fk : Xk ⟶ Spec (CommRingCat.of (ResidueField B₁))) (i : Xk ⟶ X)
    (hi : IsPullback i fk f (Spec.map (CommRingCat.ofHom (residue B₁))))
    (U : X.Opens) (hU : IsAffineOpen U) (W : Xk.Opens) (hW : W ≤ i ⁻¹ᵁ U) (hW' : i ⁻¹ᵁ U ≤ W)
    (w : Module.Dual (ResidueField B₁) V →ₗ[ResidueField B₁] (OModulePresheaf.unit fk).obj W) :
    ∃ δ : Γ(X, U), (let := algebraOfHom f U
      δ ∈ Ideal.map (algebraMap B₁ Γ(X, U)) (LinearMap.range ι)) ∧ IsFibreReading V ι f fk i U W hW
        δ w := by
  obtain rfl := le_antisymm hW hW'
  have closed : IsClosedImmersion i := MorphismProperty.of_isPullback
    (P := @IsClosedImmersion) hi.flip (IsClosedImmersion.spec_of_surjective _ residue_surjective)
  let basis := Module.finBasis (ResidueField B₁) V
  let lift := Function.surjInv (i.app_surjective U hU)
  let coeff := fun j => lift (w (basis.dualBasis j))
  have value (ξ : Module.Dual (ResidueField B₁) V) :
      w ξ = ∑ j, ξ (basis j) • w (basis.dualBasis j) := by
    have coords := congrArg w (basis.dualBasis.sum_repr ξ)
    simpa only [map_sum, map_smul, basis.dualBasis_repr] using coords.symm
  let : Algebra B₁ Γ(X, U) := algebraOfHom f U
  let δ := ∑ j, algebraMap B₁ Γ(X, U) (ι (basis j)) * coeff j
  refine ⟨δ, Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_right _ _
    (Ideal.mem_map_of_mem _ (LinearMap.mem_range.mpr ⟨basis j, rfl⟩))), ?_⟩
  refine ⟨_, basis, coeff, rfl, fun ξ => (value ξ).trans ?_⟩
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [OModulePresheaf.res_refl_apply]
  exact congrArg (fun z : (OModulePresheaf.unit fk).obj (i ⁻¹ᵁ U) => ξ (basis j) • z)
    (Function.surjInv_eq (i.app_surjective U hU) (w (basis.dualBasis j))).symm
end AlgebraicGeometry.SmallExtension
