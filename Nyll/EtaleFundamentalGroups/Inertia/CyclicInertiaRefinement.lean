/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Cyclic inertia restrictions in a common refinement -/

@[expose] public section

namespace EtaleFundamentalGroups.Inertia

/-- Divisibility of the actual image orders gives inclusion of the
restriction kernels in the original cyclic inertia group. -/
theorem cyclicRestriction_ker_le_ker_of_imageOrder_dvd
    {D A B : Type*} [Group D] [IsCyclic D] [Group A] [Group B]
    (f : D →* A) (g : D →* B)
    (h : Nat.card g.range ∣ Nat.card f.range) :
    f.ker ≤ g.ker := by
  rw [IsCyclic.subgroup_le_iff_index_dvd, Subgroup.index_ker, Subgroup.index_ker]
  exact h

/-- Under jointly faithful restrictions in a common compositum, a
surjective first restriction whose order absorbs the second is injective. -/
theorem cyclicRestriction_injective_of_joint_injective_of_order_dvd
    {D A B : Type*} [Group D] [IsCyclic D] [Group A] [Group B]
    (f : D →* A) (g : D →* B)
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hjoint : Function.Injective (f.prod g)) (h : Nat.card B ∣ Nat.card A) :
    Function.Injective f := by
  have horder : Nat.card g.range ∣ Nat.card f.range := by
    rw [MonoidHom.range_eq_top_of_surjective f hf, MonoidHom.range_eq_top_of_surjective g hg]
    simp only [Subgroup.card_top]
    exact h
  have hker := cyclicRestriction_ker_le_ker_of_imageOrder_dvd f g horder
  apply f.ker_eq_bot_iff.mp
  apply le_antisymm _ bot_le
  intro d hd
  have hd₁ : f d = 1 := hd
  have hd₂ : g d = 1 := hker hd
  apply Subgroup.mem_bot.mpr
  apply hjoint
  exact Prod.ext (hd₁.trans (map_one f).symm) (hd₂.trans (map_one g).symm)

end EtaleFundamentalGroups.Inertia
