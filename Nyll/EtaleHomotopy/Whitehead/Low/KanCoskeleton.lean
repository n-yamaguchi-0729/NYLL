/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Completion.Coskeleton
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# Coskeleta of Kan complexes

For a low dimensional horn each face lifts along the unit of the
coskeleton, and compatibility of those lifts follows from injectivity
one dimension lower. Above the truncation the horn itself is unchanged
by replacing it with the full simplex in the truncated diagram.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead

open Coskeleton

variable {n N : ℕ} {Z : SSet.{u}}

/-- The unit induces a bijection on simplices in every retained dimension. -/
theorem coskeleton_unit_simplex (Z : SSet.{u}) (hn : n ≤ N) :
    Function.Bijective (fun a : Δ[n] ⟶ Z ↦ a ≫ (unit N).app Z) := by
  have h := (isIso_iff_bijective _).mp (unit_app Z hn)
  constructor
  · intro x y e
    exact SSet.yonedaEquiv.injective (h.injective (congrArg SSet.yonedaEquiv e))
  · intro y
    obtain ⟨x, hx⟩ := h.surjective (SSet.yonedaEquiv y)
    refine ⟨SSet.yonedaEquiv.symm x, SSet.yonedaEquiv.injective ?_⟩
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hx]

/-- A horn in dimension at least two above the cutoff has the full truncation. -/
theorem truncation_horn (i : Fin (n + 2)) (hn : N < n) :
    IsIso ((SSet.truncation N).map (horn.{u} (n + 1) i).ι) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨⟨d⟩, hd⟩⟩
  apply (isIso_iff_bijective _).mpr
  refine ⟨fun _ _ h ↦ Subtype.ext h, fun y ↦ ⟨⟨y, ?_⟩, rfl⟩⟩
  change y ∈ (horn (n + 1) i).obj (op ⦋d⦌)
  rw [horn_obj_eq_univ i d (Nat.succ_lt_succ (lt_of_le_of_lt hd hn))]
  exact Set.mem_univ _

/-- All ordinary coskeleta of a Kan complex are Kan complexes. -/
instance kanComplex_coskeleton (Z : SSet.{u}) [KanComplex Z] (N : ℕ) :
    KanComplex ((SSet.cosk N).obj Z) := by
  rw [KanComplex.iff]
  intro n i f hf
  obtain hn | hn := le_or_gt n N
  · choose g hg using fun j hj ↦ (coskeleton_unit_simplex Z hn).surjective (f j hj)
    dsimp only at hg
    have hg' : horn.IsCompatible g := by
      obtain _ | m := n
      · exact trivial
      · rw [horn.isCompatible_iff]
        intro j k hj hk hjk
        apply (coskeleton_unit_simplex Z (Nat.le_of_succ_le hn)).injective
        dsimp only
        rw [Category.assoc, Category.assoc, hg, hg]
        exact hf.δ_pred_comp j k hj hk hjk
    refine ⟨hg'.liftOfKanComplex ≫ (unit N).app Z, fun j hj ↦ ?_⟩
    rw [hg'.δ_liftOfKanComplex_assoc j hj, hg]
  · have := truncation_horn.{u} i hn
    refine ⟨extend N (horn (n + 1) i).ι hf.desc, fun j hj ↦ ?_⟩
    rw [← horn.ι_ι i j hj, Category.assoc, comp_extend, hf.ι_desc]

end EtaleHomotopy.Whitehead
