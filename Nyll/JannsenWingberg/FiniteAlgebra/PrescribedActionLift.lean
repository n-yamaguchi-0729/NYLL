/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Subgroup.Map

/-! # Correcting a lift by the actual image of its kernel -/

public section

namespace ProCGroups.FiniteAlgebra

variable {G T U V : Type*} [Group G] [Group T] [Group U] [Group V]

/-- A lift can be corrected inside the same kernel to have a prescribed
action value when the actual kernel image is the full reduction kernel. -/
theorem exists_lift_prescribed_value
    (π : G →* T) (hπ : Function.Surjective π) (c : G →* U) (r : U →* V)
    (β : T → U) (hReduction : ∀ g, r (c g) = r (β (π g)))
    (hImage : π.ker.map c = r.ker) (t : T) :
    ∃ g : G, π g = t ∧ c g = β t := by
  obtain ⟨g, hg⟩ := hπ t
  let a := β t * (c g)⁻¹
  have ha : a ∈ r.ker := by
    change r (β t * (c g)⁻¹) = 1
    rw [map_mul, map_inv, hReduction, hg, mul_inv_cancel]
  have haImage : a ∈ π.ker.map c := hImage.symm ▸ ha
  obtain ⟨w, hw, hwa⟩ := haImage
  have hwπ : π w = 1 := MonoidHom.mem_ker.mp hw
  refine ⟨w * g, ?_, ?_⟩
  · rw [map_mul, hwπ, one_mul, hg]
  · rw [map_mul, hwa]
    exact inv_mul_cancel_right (β t) (c g)

end ProCGroups.FiniteAlgebra
