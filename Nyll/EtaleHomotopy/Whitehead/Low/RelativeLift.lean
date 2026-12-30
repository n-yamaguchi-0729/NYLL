/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Low.AttachOver
public import Nyll.EtaleHomotopy.Whitehead.RelativeSkeleton

/-!
# A relative lift up to a fixed dimension

Given a square, assume the right map is injective on simplices below
the cutoff and every required simplex lifts at or below the cutoff.
Successive relative attachment gives a diagonal on the relative skeleton,
with both triangles commuting.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite SSet SSet.relativeCellComplexOfMono
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead

variable {A B X Y : SSet.{u}}

/-- A partial diagonal through all dimensions for which the boundary
of an arbitrary lifted simplex is forced. -/
theorem exists_skeletal_lift (n : ℕ) (i : A ⟶ B) [Mono i] (p : X ⟶ Y)
    (g : A ⟶ X) (f : B ⟶ Y) (e : i ≫ f = g ≫ p)
    (hi : ∀ m : ℕ, m < n → Function.Injective (p.app (op ⦋m⦌)))
    (hs : ∀ m : ℕ, m ≤ n → ∀ x : B _⦋m⦌, ∃ z : X _⦋m⦌, p.app _ z = f.app _ x) :
    ∃ h : (skeletonOfMono i (n + 1) : SSet) ⟶ X,
      intoSkeleton i (n + 1) ≫ h = g ∧ h ≫ p = (skeletonOfMono i (n + 1)).ι ≫ f := by
  suffices ∀ d : ℕ, d ≤ n + 1 → ∃ h : (skeletonOfMono i d : SSet) ⟶ X,
      intoSkeleton i d ≫ h = g ∧ h ≫ p = (skeletonOfMono i d).ι ≫ f from
    this _ (le_refl _)
  intro d hd
  induction d with
  | zero =>
    refine ⟨inv (intoSkeleton i 0) ≫ g, IsIso.hom_inv_id_assoc _ _, ?_⟩
    apply (cancel_epi (intoSkeleton i 0)).mp
    rw [← Category.assoc, IsIso.hom_inv_id_assoc, intoSkeleton_ι_assoc, e]
  | succ d ih =>
    obtain ⟨h, hg, hf⟩ := ih (Nat.le_of_succ_le hd)
    have hn := Nat.le_of_succ_le_succ hd
    obtain ⟨k, hk, hkp⟩ := exists_attach_over p f h hf
      (fun m hm ↦ hi m (lt_of_lt_of_le hm hn)) (hs d hn)
    exact ⟨k, by rw [← intoSkeleton_next i d, Category.assoc, hk, hg], hkp⟩

end EtaleHomotopy.Whitehead
