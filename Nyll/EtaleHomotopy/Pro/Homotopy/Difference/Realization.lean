/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Difference.Zero

/-!
# Realizing a prescribed difference

With a filling fixed, any class in the higher homotopy group occurs
as a difference. Move the given filling to a based cube, add the
desired class, and move a representative back along the same trace.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Topology Topology.Homotopy

universe u

namespace EtaleHomotopy.Difference

open Cell CellLift

variable {n : ℕ} [NeZero n] {Z : TopCat.{u}}

/-- A class in one coefficient fiber admits a representative on a simplex
with constant boundary. -/
theorem exists_disk {z : Z} (v : Fiber n Z z) :
    ∃ g : ambient n ⟶ Z, ∃ hg : ∀ b, g (inclusion n b) = z, cl (diskLoop z g.hom hg) = v := by
  obtain ⟨p, hp⟩ := Quotient.exists_rep (Additive.toMul v)
  let D := disk.{u} n
  let g : ambient n ⟶ Z := TopCat.ofHom (p.val.comp D.symm.toContinuousMap)
  have hg (b) : g (inclusion n b) = z :=
    p.property _ ((disk_symm_mem _).mpr (Set.mem_range_self b))
  have he : diskLoop z g.hom hg = p :=
    GenLoop.ext _ _ fun x ↦ congrArg p.val (D.symm_apply_apply x)
  refine ⟨g, hg, ?_⟩
  rw [he]
  exact congrArg Additive.ofMul hp

/-- A filling realizing any prescribed difference from a given filling. -/
theorem exists_diff [Nontrivial (Fin n)] (a : shell n) (h : ambient n ⟶ Z)
    (z : Z) (hh : h (inclusion n a) = z) (v : Fiber n Z z) :
    ∃ g : ambient n ⟶ Z, ∃ e : inclusion n ≫ g = inclusion n ≫ h,
      ∃ hg : g (inclusion n a) = z, diff a g h e z hg hh = v := by
  subst z
  obtain ⟨h', K, u, hh'⟩ := forward a h h rfl
  obtain ⟨g', hg', he⟩ := exists_disk (Z := Z) (v + cl (diskLoop _ h'.hom hh'))
  obtain ⟨g, e, H, w⟩ := backward a h g' hg'
  refine ⟨g, e, ConcreteCategory.congr_hom e a, ?_⟩
  rw [diff_trace a h rfl H K w u hg' hh', he, add_sub_cancel_right]

end EtaleHomotopy.Difference
