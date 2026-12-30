/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Morphisms.AppLECongr

public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.CechObstruction
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech

/-! # Reading a fibre over a small extension on sections -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.SmallExtension AlgebraicGeometry.Scheme.TwoAffineOpenCover

private theorem transportScalar {B : Type u} [CommRing B] {X Y : Scheme.{u}}
    {f : X ⟶ Spec (.of B)} {g : Y ⟶ Spec (.of B)} {h : Y ⟶ X}
    (eq : h ≫ f = g) {U : X.Opens} {V : Y.Opens} (le : V ≤ h ⁻¹ᵁ U) (b : B) :
    (h.appLE U V le).hom ((f.sectionsRingMap U).hom b) = (g.sectionsRingMap V).hom b := by
  subst g
  exact congrArg (fun m : CommRingCat.of B ⟶ Γ(Y, V) => m.hom b) (h.sectionsRingMap_comp f le)

theorem _root_.AlgebraicGeometry.SmallExtension.IsFibreReading.appLE_of_comp_eq
    {B₁ : Type u} [CommRing B₁] {k : Type u} [Field k]
    (V : Type u) [AddCommGroup V] [Module k V] [Module B₁ V] (ι : V →ₗ[B₁] B₁)
    {X X' Xk Xk' : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of B₁)) (f' : X' ⟶ Spec (CommRingCat.of B₁))
    (fk : Xk ⟶ Spec (CommRingCat.of k)) (fk' : Xk' ⟶ Spec (CommRingCat.of k))
    (i : Xk ⟶ X) (i' : Xk' ⟶ X')
    (h : X' ⟶ X) (hh : h ≫ f = f')
    (hk : Xk' ⟶ Xk) (hhk : hk ≫ i = i' ≫ h) (hfk : hk ≫ fk = fk')
    (U : X.Opens) (W : Xk.Opens) (hW : W ≤ i ⁻¹ᵁ U)
    (U' : X'.Opens) (hU' : U' ≤ h ⁻¹ᵁ U) (W' : Xk'.Opens) (hW' : W' ≤ i' ⁻¹ᵁ U') (hWk : W' ≤ hk ⁻¹ᵁ
      W)
    (δ : Γ(X, U)) (w : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk).obj W)
    (w' : Module.Dual k V →ₗ[k] (OModulePresheaf.unit fk').obj W')
    (hw' : ∀ ξ : Module.Dual k V, w' ξ = (hk.appLE W W' hWk).hom (w ξ))
    (hw : IsFibreReading V ι f fk i U W hW δ w) :
    IsFibreReading V ι f' fk' i' U' W' hW' ((h.appLE U U' hU').hom δ) w' := by
  have natural : i.appLE U W hW ≫ hk.appLE W W' hWk =
      h.appLE U U' hU' ≫ i'.appLE U' W' hW' :=
    (Scheme.Hom.appLE_comp_appLE hk i U W W' hW hWk).trans
      ((Scheme.Hom.appLE_congr_hom hhk U W' _ _).trans
        (Scheme.Hom.appLE_comp_appLE i' h U U' W' hU' hW').symm)
  obtain ⟨n, v, a, sum, read⟩ := hw
  refine ⟨n, v, (h.appLE U U' hU').hom ∘ a, ?_, fun ξ => ?_⟩
  · rw [← sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    exact congrArg (· * (h.appLE U U' hU').hom (a j)) (transportScalar hh hU' (ι (v j))).symm
  · rw [hw' ξ, read ξ]
    change (hk.appLE W W' hWk).hom
      (∑ j, (fk.sectionsRingMap W).hom (ξ (v j)) * (i.appLE U W hW).hom (a j)) =
        ∑ j, (fk'.sectionsRingMap W').hom (ξ (v j)) *
          (i'.appLE U' W' hW').hom ((h.appLE U U' hU').hom (a j))
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, transportScalar hfk hWk]
    exact congrArg ((fk'.sectionsRingMap W').hom (ξ (v j)) * ·)
      (congrArg (fun m : Γ(X, U) ⟶ Γ(Xk', W') => m.hom (a j)) natural)
