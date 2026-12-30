/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Topology.ContinuousCrossedHom
public import Mathlib.RepresentationTheory.Continuous.TopRep
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Crossed-Hom counts under the same group and coefficient equivalences -/

public section

namespace JannsenWingberg

open ContinuousCohomology

universe u v

private theorem crossedHom_ext_of_values
    {G : Type u} [Group G] [TopologicalSpace G] {X : TopRep.{u} ℤ G}
    {c d : CrossedHom X} (h : ∀ g, c.toFun g = d.toFun g) : c = d := by
  cases c
  cases d
  congr 1
  exact funext h

/-- Transporting the original group and coefficient by the supplied continuous
equivalences preserves the crossed-Hom count, including across universes. -/
theorem card_crossedHom_eq_of_actionEquiv
    {G : Type u} [Group G] [TopologicalSpace G]
    {H : Type v} [Group H] [TopologicalSpace H]
    (X : TopRep.{u} ℤ G) (Y : TopRep.{v} ℤ H)
    (eG : H ≃ₜ* G) (eX : X ≃ₜ+ Y)
    (hAction : ∀ h x, eX (X.ρ (eG h) x) = Y.ρ h (eX x)) :
    Nat.card (CrossedHom X) = Nat.card (CrossedHom Y) := by
  have hBack (g : G) (y : Y) :
      eX.symm (Y.ρ (eG.symm g) y) = X.ρ g (eX.symm y) := by
    apply eX.injective
    rw [eX.apply_symm_apply]
    have h := hAction (eG.symm g) (eX.symm y)
    rw [eG.apply_symm_apply, eX.apply_symm_apply] at h
    exact h.symm
  let forward (c : CrossedHom X) : CrossedHom Y :=
    { toFun := fun h => eX (c.toFun (eG h))
      continuous_toFun := eX.continuous.comp (c.continuous_toFun.comp eG.continuous)
      map_mul := fun a b => by
        rw [map_mul, c.map_mul, map_add, hAction] }
  let backward (c : CrossedHom Y) : CrossedHom X :=
    { toFun := fun g => eX.symm (c.toFun (eG.symm g))
      continuous_toFun := eX.symm.continuous.comp (c.continuous_toFun.comp eG.symm.continuous)
      map_mul := fun a b => by
        rw [map_mul, c.map_mul, map_add, hBack] }
  refine Nat.card_congr ⟨forward, backward, ?_, ?_⟩
  · intro c
    apply crossedHom_ext_of_values
    intro g
    change eX.symm (eX (c.toFun (eG (eG.symm g)))) = c.toFun g
    rw [eG.apply_symm_apply, eX.symm_apply_apply]
  · intro c
    apply crossedHom_ext_of_values
    intro h
    change eX (eX.symm (c.toFun (eG.symm (eG h)))) = c.toFun h
    rw [eG.symm_apply_apply, eX.apply_symm_apply]

end JannsenWingberg
