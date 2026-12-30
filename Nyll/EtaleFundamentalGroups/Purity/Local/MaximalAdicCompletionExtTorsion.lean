/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.Category.ModuleCat.Ext.Basic

/-!
# Torsion input for maximal-adic Ext base change

An ideal that kills the first argument also kills every Ext group.
This gives the torsion hypothesis for scalar extension to the completion.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

universe u v

open CategoryTheory CategoryTheory.Abelian

variable {R : Type u} [CommRing R] [Small.{v} R]

/-- An annihilator of the first variable annihilates the corresponding
`Ext` group. -/
theorem ext_isTorsionBySet_of_left
    {Q N : ModuleCat.{v} R} {s : Set R}
    (hQ : Module.IsTorsionBySet R Q s) (i : ℕ) :
    Module.IsTorsionBySet R (Ext Q N i) s := by
  rw [Module.isTorsionBySet_iff_subset_annihilator] at hQ ⊢
  intro r hr
  exact Module.mem_annihilator.mpr fun x ↦ by
    have hzero := Ext.postcomp_smul_id_eq_zero_of_mem_annihilator
      (M := N) (N := Q) (hQ hr) i
    have hx := ConcreteCategory.congr_hom hzero x
    simpa [Ext.mk₀_smul] using hx

end EtaleFundamentalGroups

end
