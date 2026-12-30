/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OrderedAffineCoverCochainPullback

/-! # Differentials commute with refinement pullbacks -/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.OModulePresheaf

theorem d_unitPullback
    {R R' : Type u} [CommRing R] [CommRing R'] {X Y : Scheme.{u}}
    (πX : X ⟶ Spec (CommRingCat.of R')) (πY : Y ⟶ Spec (CommRingCat.of R))
    (h : X ⟶ Y) (𝒲 : X.OrderedAffineCover) (𝒦 : Y.OrderedAffineCover) (lam : 𝒲.ι → 𝒦.ι)
    (hlam : ∀ w, 𝒲.U w ≤ h ⁻¹ᵁ 𝒦.U (lam w)) (n : ℕ) (z : (OModulePresheaf.unit πY).cochain 𝒦 n) :
    (OModulePresheaf.unit πX).d 𝒲 n (OModulePresheaf.unitPullback (πX := πX) h 𝒲 𝒦 lam hlam n z) =
      OModulePresheaf.unitPullback (πX := πX) h 𝒲 𝒦 lam hlam (n + 1) ((OModulePresheaf.unit πY).d 𝒦
        n z) := by
  unfold unitPullback
  rw [← ores_od, od_ounitPullback]
  exact congrArg (fun y => (unit πX).ores 𝒲 (n + 1)
    (ounitPullback (πX := πX) (πY := πY) h 𝒲 𝒦 lam hlam (n + 1) y))
    (CechCochains.c_chainMap 𝒦.U (unit πY).cechAb n z).symm

end AlgebraicGeometry.OModulePresheaf
