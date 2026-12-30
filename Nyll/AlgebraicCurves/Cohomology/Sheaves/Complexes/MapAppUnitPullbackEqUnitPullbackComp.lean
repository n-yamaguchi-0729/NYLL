/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OrderedAffineCoverCochainPullback

/-! # Composition of refinements with inverse images -/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.OModulePresheaf

theorem map_app_unitPullback_eq_unitPullback_comp
    {R R' R'' : Type u} [CommRing R] [CommRing R'] [CommRing R''] {X X' Y : Scheme.{u}}
    (πX : X ⟶ Spec (CommRingCat.of R')) (πX' : X' ⟶ Spec (CommRingCat.of R'')) (πY : Y ⟶ Spec
      (CommRingCat.of R))
    (h : X ⟶ Y) (g : X' ⟶ X) [IsAffineHom g]
    (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w))
    (hlam' : ∀ w : (𝒲.preimage g).ι, (𝒲.preimage g).U w ≤ (g ≫ h) ⁻¹ᵁ 𝒦.U (lam w))
    (n : ℕ) (z : (OModulePresheaf.unit πY).cochain 𝒦 n) (s : (𝒲.preimage g).Idx n) :
    (X'.presheaf.map (homOfLE ((𝒲.preimage_inter g s).le)).op).hom
        ((g.app (𝒲.inter s)).hom (OModulePresheaf.unitPullback (πX := πX) h 𝒲 𝒦 lam hlam n z s))
      = OModulePresheaf.unitPullback (πX := πX') (g ≫ h) (𝒲.preimage g) 𝒦 lam hlam' n z s := by
  let t := lam ∘ s.val
  let e := 𝒲.ointer_le_preimage_ointer_comp h 𝒦 lam hlam s.val
  exact congrArg (fun f : Γ(Y, Stacks.CechKunneth.inter 𝒦.U t) ⟶ Γ(X', (𝒲.preimage g).inter s) =>
      f.hom ((unit πY).oext 𝒦 n z t))
    (Scheme.Hom.appLE_comp_appLE g h _ _ _ e ((𝒲.preimage_inter g s).le))

end AlgebraicGeometry.OModulePresheaf
