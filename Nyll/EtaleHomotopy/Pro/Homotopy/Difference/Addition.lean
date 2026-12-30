/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Difference.Trace

/-!
# Addition of differences

Move three fillings by a common trace. At the end all three are
based cubes at the original mark and the identity follows by
cancelling the class of the middle filling.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace EtaleHomotopy.Difference

open Cell CellLift

variable {n : ℕ} [NeZero n] [Nontrivial (Fin n)] {Z : TopCat.{u}} (a : shell.{u} n)

/-- A common trace computes the difference as subtraction in one fiber. -/
theorem diff_trace (f : ambient n ⟶ Z) {g h g' h' : ambient n ⟶ Z}
    {e : inclusion n ≫ g = inclusion n ≫ h} {z : Z}
    {hg : g (inclusion n a) = z} {hh : h (inclusion n a) = z}
    (hf : f (inclusion n a) = z)
    (H : g.hom.Homotopy g'.hom) (K : h.hom.Homotopy h'.hom)
    (w : ∀ t b, H (t, inclusion n b) = trace a f b t)
    (v : ∀ t b, K (t, inclusion n b) = trace a f b t)
    (hg' : ∀ b, g' (inclusion n b) = z) (hh' : ∀ b, h' (inclusion n b) = z) :
    diff a g h e z hg hh = cl (diskLoop z g'.hom hg') - cl (diskLoop z h'.hom hh') := by
  have e' : inclusion n ≫ g' = inclusion n ≫ h' :=
    ConcreteCategory.hom_ext _ _ fun b ↦ (hg' b).trans (hh' b).symm
  refine (act_refl _).symm.trans (Eq.trans ?_ (diff_constant a g' h' e' z hg' hh'))
  exact act_diff_homotopy a H K (fun t b ↦ (w t b).trans (v t b).symm) (Path.refl z)
    (fun t ↦ ((w t a).trans ((trace_mark a f t).trans hf)).symm)

/-- Difference is additive over three fillings of the same boundary. -/
theorem diff_add (g h k : ambient n ⟶ Z) (e : inclusion n ≫ g = inclusion n ≫ h)
    (e' : inclusion n ≫ h = inclusion n ≫ k) (z : Z)
    (hg : g (inclusion n a) = z) (hh : h (inclusion n a) = z) (hk : k (inclusion n a) = z) :
    diff a g h e z hg hh + diff a h k e' z hh hk = diff a g k (e.trans e') z hg hk := by
  subst z
  obtain ⟨g', H, w, hg'⟩ := forward a g g rfl
  obtain ⟨h', K, v, hh'⟩ := forward a g h e.symm
  obtain ⟨k', L, u, hk'⟩ := forward a g k (e.trans e').symm
  rw [diff_trace a g rfl H K w v hg' hh', diff_trace a g rfl K L v u hh' hk',
    diff_trace a g rfl H L w u hg' hk', sub_add_sub_cancel]

/-- The difference of a filling with itself is zero. -/
theorem diff_refl (g : ambient n ⟶ Z) (z : Z) (hg : g (inclusion n a) = z) :
    diff a g g rfl z hg hg = 0 :=
  add_left_cancel ((diff_add a g g g rfl rfl z hg hg hg).trans (add_zero _).symm)

/-- Interchanging the fillings reverses the difference. -/
theorem diff_symm (g h : ambient n ⟶ Z) (e : inclusion n ≫ g = inclusion n ≫ h) (z : Z)
    (hg : g (inclusion n a) = z) (hh : h (inclusion n a) = z) :
    diff a h g e.symm z hh hg = -diff a g h e z hg hh :=
  eq_neg_of_add_eq_zero_left ((diff_add a h g h e.symm e z hh hg hh).trans (diff_refl a h z hh))

end EtaleHomotopy.Difference
