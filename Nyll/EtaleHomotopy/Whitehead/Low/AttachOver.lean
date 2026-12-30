/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Low.Attachment

/-!
# Relative attachment over a fixed map

If a projection is injective below the dimension of a cell, every lift
of the prescribed simplex automatically has the required boundary. We
apply this observation simultaneously to all the new relative cells.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite SSet SSet.relativeCellComplexOfMono
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead

variable {A B X Y : SSet.{u}} {i : A ⟶ B} {d : ℕ}

private theorem boundary_cancel (p : X ⟶ Y)
    (hi : ∀ m : ℕ, m < d → Function.Injective (p.app (op ⦋m⦌)))
    {s t : (∂Δ[d] : SSet) ⟶ X} (h : s ≫ p = t ≫ p) : s = t := by
  obtain _ | n := d
  · exact boundary.hom_ext₀
  refine boundary.hom_ext fun j ↦ SSet.yonedaEquiv.injective ?_
  apply hi n (Nat.lt_succ_self n)
  rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc, h]

/-- Attach all new cells over a given map using arbitrary lifts of their
values along a projection injective in smaller dimensions. -/
theorem exists_attach_over (p : X ⟶ Y) (f : B ⟶ Y)
    (g : (skeletonOfMono i d : SSet) ⟶ X)
    (e : g ≫ p = (skeletonOfMono i d).ι ≫ f)
    (hi : ∀ m : ℕ, m < d → Function.Injective (p.app (op ⦋m⦌)))
    (hs : ∀ x : B _⦋d⦌, ∃ z : X _⦋d⦌, p.app _ z = f.app _ x) :
    ∃ h : (skeletonOfMono i (d + 1) : SSet) ⟶ X,
      r i d ≫ h = g ∧ h ≫ p = (skeletonOfMono i (d + 1)).ι ≫ f := by
  choose y hy using fun c : Cell i d ↦ hs c.simplex
  have hw (c : Cell i d) : ∂Δ[d].ι ≫ SSet.yonedaEquiv.symm (y c) =
      c.ιSigmaBoundary ≫ t i d ≫ g := by
    apply boundary_cancel p hi
    rw [Category.assoc, Category.assoc, Category.assoc, e, c.ι_t_ι_eq_ι_l_b_ι_assoc,
      c.ι_b_ι_assoc, SSet.yonedaEquiv_symm_comp, hy]
    exact congrArg (∂Δ[d].ι ≫ ·) (SSet.yonedaEquiv_symm_comp c.simplex f).symm
  obtain ⟨h, hr, hc⟩ := exists_attach g y hw
  refine ⟨h, hr, (isPushout i d).hom_ext ?_ ?_⟩
  · rw [← Category.assoc, hr, e]
    rfl
  · apply Sigma.hom_ext
    intro c
    change c.ιSigmaStdSimplex ≫ b i d ≫ h ≫ p =
      c.ιSigmaStdSimplex ≫ b i d ≫ (skeletonOfMono i (d + 1)).ι ≫ f
    rw [c.ι_b_ι_assoc, ← Category.assoc (b i d), ← Category.assoc, hc,
      SSet.yonedaEquiv_symm_comp, hy]
    exact (SSet.yonedaEquiv_symm_comp c.simplex f).symm

end EtaleHomotopy.Whitehead
