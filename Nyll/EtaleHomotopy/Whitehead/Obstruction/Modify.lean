/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Obstruction.FaceDifference
public import Nyll.EtaleHomotopy.Whitehead.Low.Modify
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.Restriction

/-!
# Realization of normalized cochains by changes in the top dimension

Each prescribed difference is realized by a replacement simplex.
The choice leaves zero entries unchanged, so it respects degeneracies
and the original restriction to the subcomplex. We take the old face
minus the replacement in the fiber at the old face.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead.Obstruction

variable {k : ℕ} {Z : TopCat.{u}}

private theorem exists_difference_fixed (x : layer k Z _⦋k + 2⦌)
    (v : (coefficients k Z).fiber x) :
    ∃ y : layer k Z _⦋k + 2⦌, ∃ e : SameBoundary x y, faceDifference e = v ∧ (v = 0 → y = x) := by
  by_cases h : v = 0
  · exact ⟨x, fun _ ↦ rfl, (faceDifference_refl x).trans h.symm, fun _ ↦ rfl⟩
  obtain ⟨t, ht, he, hd⟩ := Singular.exists_difference (actual x) (vertex x) (vertex_actual x) (-v)
  let y := (includeSingular k Z).app _ t
  have hy : SameBoundary y x := by
    intro j
    unfold y
    rw [← SSet.δ_naturality_apply, ht j, SSet.δ_naturality_apply, include_actual]
  refine ⟨y, hy.symm, ?_, fun e ↦ (h e).elim⟩
  have hy' : actual y = t := actual_include t
  clear_value y
  subst t
  exact (Singular.difference_symm _ _ ht (vertex x) he (vertex_actual x)).trans
    ((congrArg Neg.neg hd).trans (neg_neg v))

variable {A B : SSet.{u}} (i : A ⟶ B) (b : B ⟶ layer k Z)

/-- Realize a relative normalized cochain as a modification fixing the subspace. -/
theorem modify_by_cochain (c : ((coefficients k Z).pullback b).normalizedCochains.X (k + 2))
    (hc : (((coefficients k Z).pullback b).restrictNormalized i).f _ c = 0) :
    ∃ b' : B ⟶ layer k Z, i ≫ b' = i ≫ b ∧
      (∀ s : B _⦋k + 1⦌, b.app _ s = b'.app _ s) ∧
      ∀ t : B _⦋k + 2⦌, ∃ e : SameBoundary (b.app _ t) (b'.app _ t),
        faceDifference e = ((coefficients k Z).pullback b).normalizedEval t c := by
  let L := (coefficients k Z).pullback b
  choose y hy hd hf using fun x : B _⦋k + 2⦌ ↦
    exists_difference_fixed (b.app _ x) (L.normalizedEval x c)
  obtain ⟨g, hg, he, hm⟩ := modify_coskeleton i b y (fun x ↦ (hy x).symm)
    (fun s hs ↦ hf s (L.normalizedEval_degenerate c s hs))
    (fun a ↦ hf _ ((L.restrictNormalized_eq_zero_iff i c).mp hc a))
  refine ⟨g, hg, fun s ↦ (hm s).symm, fun t ↦ ?_⟩
  rw [he t]
  exact ⟨hy t, hd t⟩

end EtaleHomotopy.Whitehead.Obstruction
