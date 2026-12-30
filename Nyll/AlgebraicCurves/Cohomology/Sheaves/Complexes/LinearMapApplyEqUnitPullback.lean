/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OrderedAffineCoverCochainPullback

/-! # Linearity over a common base -/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.OModulePresheaf


private noncomputable def sectionAlong {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    (π : Y ⟶ Spec (.of R)) (h : X ⟶ Y) {W : X.Opens} {T : Y.Opens}
    (e : W ≤ h ⁻¹ᵁ T) : (unit π).obj T →ₗ[R] (unit (h ≫ π)).obj W :=
  let := Scheme.TwoAffineOpenCover.algebraOfHom π T
  let := Scheme.TwoAffineOpenCover.algebraOfHom (h ≫ π) W
  let f : Γ(Y, T) →ₐ[R] Γ(X, W) :=
    { (h.appLE T W e).hom with
      commutes' := fun r => by
        change (π.appLE ⊤ T le_top ≫ h.appLE T W e).hom ((Scheme.ΓSpecIso (.of R)).inv.hom r) =
          ((h ≫ π).appLE ⊤ W le_top).hom ((Scheme.ΓSpecIso (.of R)).inv.hom r)
        erw [Scheme.Hom.appLE_comp_appLE] }
  f.toLinearMap

theorem exists_linearMap_apply_eq_unitPullback
    {R : Type u} [CommRing R] {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (CommRingCat.of R)) (πY : Y ⟶ Spec (CommRingCat.of R))
    (h : X ⟶ Y) (hh : h ≫ πY = πX)
    (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (n : ℕ) :
    ∃ L : (OModulePresheaf.unit πY).cochain 𝒦 n →ₗ[R] (OModulePresheaf.unit πX).cochain 𝒲 n,
      ∀ z, L z = OModulePresheaf.unitPullback (πX := πX) h 𝒲 𝒦 lam hlam n z := by
  subst πX
  let p (s : 𝒲.Idx n) := sectionAlong πY h
    (𝒲.ointer_le_preimage_ointer_comp h 𝒦 lam hlam s.val)
  let projection (s : 𝒲.Idx n) :
      (unit πY).ocochain 𝒦 n →ₗ[R] (unit πY).obj (Stacks.CechKunneth.inter 𝒦.U (lam ∘ s.val)) :=
    LinearMap.proj (φ := fun t : 𝒦.OIdx n => (unit πY).obj (Stacks.CechKunneth.inter 𝒦.U t))
      (lam ∘ s.val)
  exact ⟨LinearMap.pi fun s => p s ∘ₗ projection s ∘ₗ (unit πY).oext 𝒦 n, fun _ => rfl⟩

end AlgebraicGeometry.OModulePresheaf
