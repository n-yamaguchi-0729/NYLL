/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OrderedAffineCoverCochainPullback

/-! # Inverse-image covers preserve index order -/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.OModulePresheaf

theorem unitPullback_comap_id_apply
    {R R' : Type u} [CommRing R] [CommRing R'] {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (CommRingCat.of R')) (πY : Y ⟶ Spec (CommRingCat.of R))
    (h : X ⟶ Y) [IsAffineHom h] (𝒦 : Y.OrderedAffineCover)
    (hlam : ∀ w : (𝒦.preimage h).ι, (𝒦.preimage h).U w ≤ h ⁻¹ᵁ 𝒦.U w)
    (n : ℕ) (z : (OModulePresheaf.unit πY).cochain 𝒦 n) (s : (𝒦.preimage h).Idx n) :
    OModulePresheaf.unitPullback (πX := πX) h (𝒦.preimage h) 𝒦 (fun w => w) hlam n z s =
      (X.presheaf.map (homOfLE ((𝒦.preimage_inter h s).le)).op).hom
        ((h.app (𝒦.inter s)).hom (z s)) := by
  unfold unitPullback
  erw [ores_apply, ounitPullback_along]
  change along πX πY h ((𝒦.preimage_inter h s).le)
      ((unit πY).ores 𝒦 n ((unit πY).oext 𝒦 n z) s) = _
  exact congrArg (along πX πY h (𝒦.preimage_inter h s).le)
    (CechCochains.c_on_ord 𝒦.U (unit πY).cechAb z s)

end AlgebraicGeometry.OModulePresheaf
