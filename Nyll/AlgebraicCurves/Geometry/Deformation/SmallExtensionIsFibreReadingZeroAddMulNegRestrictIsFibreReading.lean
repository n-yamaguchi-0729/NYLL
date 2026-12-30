/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Nyll.AlgebraicCurves.Geometry.Deformation.SmallExtensionIsFibreReadingAppLE
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OrderedAffineCoverCochainPullback

/-! # Sections admitting a fibre reading form an ideal -/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

open SmallExtension Scheme.TwoAffineOpenCover

theorem SmallExtension.isFibreReading_zero_add_mul_neg_restrict_and_exists_isFibreReading
    {B₁ : Type u} [CommRing B₁] {k : Type u} [Field k]
    (V : Type u) [AddCommGroup V] [Module k V] [Module B₁ V] (ι : V →ₗ[B₁] B₁)
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of B₁))
    {Xk : Scheme.{u}} (fk : Xk ⟶ Spec (CommRingCat.of k)) (i : Xk ⟶ X)
    (U : X.Opens) (W : Xk.Opens) (hW : W ≤ i ⁻¹ᵁ U) :
    IsFibreReading V ι f fk i U W hW 0 0 ∧
    (∀ (δ δ' : Γ(X, U)) (w w' : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).obj W),
        IsFibreReading V ι f fk i U W hW δ w → IsFibreReading V ι f fk i U W hW δ' w' →
          IsFibreReading V ι f fk i U W hW (δ + δ') (w + w')) ∧
    (∀ (δ s : Γ(X, U)) (w w' : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).obj W),
        IsFibreReading V ι f fk i U W hW δ w →
          (∀ ξ : Module.Dual k V, w' ξ =
            (show Γ(Xk, W) from (OModulePresheaf.unit fk).res hW
              (show (OModulePresheaf.unit fk).obj (i ⁻¹ᵁ U) from (i.app U).hom s)) • w ξ) →
          IsFibreReading V ι f fk i U W hW (s * δ) w') ∧
    (∀ (δ : Γ(X, U)) (w : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).obj W),
        IsFibreReading V ι f fk i U W hW δ w → IsFibreReading V ι f fk i U W hW (-δ) (-w)) ∧
    (∀ (δ : Γ(X, U)) (w : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).obj W)
        (U' : X.Opens) (W' : Xk.Opens) (hU' : U' ≤ U) (hW'W : W' ≤ W) (hW' : W' ≤ i ⁻¹ᵁ U'),
        IsFibreReading V ι f fk i U W hW δ w →
          IsFibreReading V ι f fk i U' W' hW' ((X.presheaf.map (homOfLE hU').op).hom δ)
            (((OModulePresheaf.unit fk).res hW'W).comp w)) ∧
    (∀ δ : Γ(X, U), (let : Algebra B₁ Γ(X, U) := algebraOfHom f U
        δ ∈ Ideal.map (algebraMap B₁ Γ(X, U)) (LinearMap.range ι)) →
        ∃ w : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).obj W, IsFibreReading V ι f fk i U W
          hW δ w) := by
  let : Algebra B₁ Γ(X, U) := algebraOfHom f U
  let : Algebra k Γ(Xk, W) := algebraOfHom fk W
  let read := IsFibreReading V ι f fk i U W hW
  let ρ := (i.appLE U W hW).hom
  have empty : read 0 0 := by
    refine ⟨0, Fin.elim0, Fin.elim0, ?_, fun ξ => ?_⟩ <;>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, LinearMap.zero_apply]
  have join : ∀ a b u v, read a u → read b v → read (a + b) (u + v) := by
    rintro a b u v ⟨m, x, p, rfl, hu⟩ ⟨n, y, q, rfl, hv⟩
    refine ⟨m + n, Fin.append x y, Fin.append p q, ?_, fun ξ => ?_⟩
    · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right]
    · simp only [LinearMap.add_apply, hu, hv, Fin.sum_univ_add, Fin.append_left, Fin.append_right]
  have scale : ∀ a b u (v : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).obj W),
      read a u → (∀ ξ, v ξ = ρ b • u ξ) → read (b * a) v := by
    rintro a b u v ⟨n, x, p, rfl, hu⟩ hv
    refine ⟨n, x, fun j => b * p j, ?_, fun ξ => ?_⟩
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    · rw [hv, hu, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      change ρ b * (algebraMap k Γ(Xk, W) (ξ (x j)) * ρ (p j)) =
        algebraMap k Γ(Xk, W) (ξ (x j)) * ρ (b * p j)
      rw [map_mul, mul_left_comm]
  refine ⟨empty, join, scale, ?_, ?_, ?_⟩
  · intro a w ha
    rw [← neg_one_mul a]
    apply scale _ _ _ _ ha
    intro ξ
    rw [map_neg, map_one, neg_smul, one_smul, LinearMap.neg_apply]
  · intro a w U' W' hu hw le ha
    exact IsFibreReading.appLE_of_comp_eq V ι f f fk fk i i (𝟙 X) (Category.id_comp f)
      (𝟙 Xk) ((Category.id_comp i).trans (Category.comp_id i).symm) (Category.id_comp fk)
      U W hW U' hu W' le hw a w _ (fun _ => rfl) ha
  · let J : Ideal Γ(X, U) :=
      { carrier := {a | ∃ w, read a w}
        zero_mem' := ⟨0, empty⟩
        add_mem' := by
          rintro a b ⟨u, hu⟩ ⟨v, hv⟩
          exact ⟨u + v, join a b u v hu hv⟩
        smul_mem' := by
          rintro b a ⟨u, hu⟩
          exact ⟨(LinearMap.mulLeft k (ρ b)).comp u, scale a b u _ hu (fun _ => rfl)⟩ }
    have bound : Ideal.map (algebraMap B₁ Γ(X, U)) (LinearMap.range ι) ≤ J := by
      apply Ideal.map_le_iff_le_comap.mpr
      rintro _ ⟨x, rfl⟩
      refine ⟨(Module.Dual.eval k V x).smulRight (show (OModulePresheaf.unit fk).obj W from ρ 1),
        1, fun _ => x, fun _ => 1, ?_, fun ξ => ?_⟩
      · rw [Fin.sum_univ_one, mul_one]
      · rw [Fin.sum_univ_one]
        rfl
    exact fun _ h => bound h

end AlgebraicGeometry
