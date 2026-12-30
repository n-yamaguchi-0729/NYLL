/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Difference.Constant

/-!
# Paths in a disk and on its boundary

Cubical interpolation compares any two paths in a disk relative to
their endpoints. In dimension at least two a path from the origin to
a boundary point can also be chosen entirely on the boundary.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped unitInterval

universe u

namespace EtaleHomotopy.Difference

open CellLift Higher.Collar Cell

variable {n : ℕ} [NeZero n]

/-- Interpolation in the cube. -/
def line (x y : Box n) : Path x y where
  toFun t i := mix t (x i) (y i)
  continuous_toFun := by fun_prop
  source' := funext fun _ ↦ mix_zero _ _
  target' := funext fun _ ↦ mix_one _ _

/-- The path in a simplex from the cubical origin to a point. -/
def radial (a : ambient.{u} n) : Path (disk n 0) a :=
  ((line 0 ((disk n).symm a)).map (disk n).continuous).cast rfl
    ((disk n).apply_symm_apply a).symm

theorem path_homotopic {x y : ambient.{u} n} (p q : Path x y) : p.Homotopic q := by
  let D := disk.{u} n
  refine ⟨{
    toFun := fun w ↦ D (fun i ↦ mix w.1 (D.symm (p w.2) i) (D.symm (q w.2) i))
    continuous_toFun := by fun_prop
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    simp only [mix_zero]
    exact D.apply_symm_apply _
  · intro t
    simp only [mix_one]
    exact D.apply_symm_apply _
  · rintro t u (rfl | hu)
    · change D (fun i ↦ mix t (D.symm (p 0) i) (D.symm (q 0) i)) = p 0
      simp only [p.source, q.source, mix_self]
      exact D.apply_symm_apply _
    · obtain rfl : u = 1 := hu
      change D (fun i ↦ mix t (D.symm (p 1) i) (D.symm (q 1) i)) = p 1
      simp only [p.target, q.target, mix_self]
      exact D.apply_symm_apply _

/-- Any constant boundary map takes a radial path into a null path. -/
theorem radial_null [Nontrivial (Fin n)] {Z : TopCat.{u}} (a : shell n)
    (g : ambient n ⟶ Z) (hg : ∀ b, g (inclusion n b) = g (disk n 0)) :
    (((radial (inclusion n a)).map g.hom.continuous).cast rfl (hg a).symm).Homotopic
      (Path.refl (g (disk n 0))) := by
  let D := disk.{u} n
  let x := D.symm (inclusion n a)
  have hx : x ∈ Cube.boundary (Fin n) := (disk_symm_mem _).mpr (Set.mem_range_self _)
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := exists_ne i
  let b : Box n := Function.update 0 i (x i)
  let p := (line 0 b).trans (line b x)
  have hp (t : I) : p t ∈ Cube.boundary (Fin n) := by
    unfold p
    rw [Path.trans_apply]
    split
    · refine ⟨j, Or.inl ?_⟩
      change mix _ 0 (b j) = 0
      rw [show b j = 0 from Function.update_of_ne hj _ _, mix_self]
    · refine ⟨i, ?_⟩
      have he (s : I) : line b x s i = x i := by
        change mix s (b i) (x i) = x i
        rw [show b i = x i from Function.update_self _ _ _, mix_self]
      rw [he]
      exact hi
  let q : Path (D 0) (inclusion n a) :=
    (p.map D.continuous).cast rfl (D.apply_symm_apply _).symm
  have e : ((q.map g.hom.continuous).cast rfl (hg a).symm) = Path.refl (g (D 0)) := by
    apply Path.ext
    funext t
    obtain ⟨b', hb'⟩ := (disk_mem.{u} _).mpr (hp t)
    exact (congrArg g hb'.symm).trans (hg b')
  rw [← e]
  exact ⟨((path_homotopic (radial _) q).some.map g.hom).pathCast rfl (hg a).symm⟩

end EtaleHomotopy.Difference
