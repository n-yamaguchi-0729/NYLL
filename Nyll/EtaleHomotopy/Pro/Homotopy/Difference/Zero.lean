/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Difference.Addition
public import Nyll.EtaleHomotopy.Pro.Homotopy.Difference.Relative

/-!
# Vanishing of a difference

A common trace reduces vanishing to equality of based cube classes.
A relative homotopy at the end of the trace pulls back to one at the
start. Conversely, a relative homotopy changes neither difference nor
mark, so the difference equals that of a filling with itself.
-/

@[expose] public section

noncomputable section

open CategoryTheory ContinuousMap

universe u

namespace EtaleHomotopy.Difference

open Cell CellLift

variable {n : ℕ} [NeZero n] {Z : TopCat.{u}}

theorem relative_of_class {g h : ambient n ⟶ Z} {z : Z}
    {hg : ∀ b, g (inclusion n b) = z} {hh : ∀ b, h (inclusion n b) = z}
    (e : cl (diskLoop z g.hom hg) = cl (diskLoop z h.hom hh)) :
    g.hom.HomotopicRel h.hom (Set.range (inclusion n)) := by
  have he : GenLoop.Homotopic (diskLoop z g.hom hg) (diskLoop z h.hom hh) :=
    Quotient.exact (Additive.ofMul.injective e)
  obtain ⟨H⟩ := he
  let D := disk.{u} n
  refine ⟨{
    toFun := fun p ↦ H (p.1, D.symm p.2)
    continuous_toFun := H.continuous.comp
      (continuous_fst.prodMk (D.symm.continuous.comp continuous_snd))
    map_zero_left := fun x ↦ (H.apply_zero _).trans (congrArg g (D.apply_symm_apply x))
    map_one_left := fun x ↦ (H.apply_one _).trans (congrArg h (D.apply_symm_apply x))
    prop' := fun t x hx ↦ ?_ }⟩
  exact (H.eq_fst t ((disk_symm_mem _).mpr hx)).trans (congrArg g (D.apply_symm_apply x))

/-- Two fillings have zero difference precisely when they are homotopic
relative to their common boundary. -/
theorem diff_eq_zero [Nontrivial (Fin n)] (a : shell n) (g h : ambient n ⟶ Z)
    (e : inclusion n ≫ g = inclusion n ≫ h) (z : Z)
    (hg : g (inclusion n a) = z) (hh : h (inclusion n a) = z) :
    diff a g h e z hg hh = 0 ↔ g.hom.HomotopicRel h.hom (Set.range (inclusion n)) := by
  constructor
  · subst z
    obtain ⟨g', H, w, hg'⟩ := forward a g g rfl
    obtain ⟨h', K, v, hh'⟩ := forward a g h e.symm
    rw [diff_trace a g rfl H K w v hg' hh', sub_eq_zero]
    intro eq
    exact relative_of_deformation H K (fun t b ↦ (w t b).trans (v t b).symm)
      (relative_of_class eq)
  · rintro ⟨H⟩
    refine (act_refl _).symm.trans (Eq.trans ?_ (diff_refl a h z hh))
    exact act_diff_homotopy a H.toHomotopy (ContinuousMap.Homotopy.refl h.hom)
      (fun t b ↦ H.eq_snd t (Set.mem_range_self b)) (Path.refl z)
      (fun t ↦ ((H.eq_fst t (Set.mem_range_self a)).trans hg).symm)

end EtaleHomotopy.Difference
