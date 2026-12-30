/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Exchange.Difference

/-!
# Linear interpolation of adjacent cofaces

On the boundary the interpolation stays in the union of the other
faces and the common part of the two selected faces. Indeed, a
missing coordinate either persists throughout the interpolation or
is exactly the one on which the two cofaces differ.
-/

@[expose] public section

noncomputable section

open CategoryTheory Convexity
open scoped Simplicial unitInterval

universe u

namespace EtaleHomotopy.Singular

open Cell Subdivision

variable {n : ℕ}

/-- Barycentric interpolation. -/
def blend (x y : Simplex n) (t : I) : Simplex n :=
  convexCombPair (1 - t.val) t.val (sub_nonneg.mpr t.property.2) t.property.1
    (sub_add_cancel _ _) x y

@[fun_prop]
theorem continuous_blend {A : Type*} [TopologicalSpace A]
    {x y : A → Simplex n} {t : A → I} (hx : Continuous x) (hy : Continuous y)
    (ht : Continuous t) : Continuous (fun a ↦ blend (x a) (y a) (t a)) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
  refine continuous_pi fun i ↦ ?_
  change Continuous fun a ↦ (blend (x a) (y a) (t a)).weights i
  simp only [blend, StdSimplex.weights_convexCombPair, add_apply, smul_apply, smul_eq_mul]
  fun_prop

theorem blend_zero (x y : Simplex n) : blend x y 0 = x := by
  apply StdSimplex.ext
  rw [blend, StdSimplex.weights_convexCombPair, Set.Icc.coe_zero,
    sub_zero, one_smul, zero_smul, add_zero]

theorem blend_one (x y : Simplex n) : blend x y 1 = y := by
  apply StdSimplex.ext
  rw [blend, StdSimplex.weights_convexCombPair, Set.Icc.coe_one,
    sub_self, zero_smul, one_smul, zero_add]

theorem blend_self (x : Simplex n) (t : I) : blend x x t = x := by
  apply StdSimplex.ext
  rw [blend, StdSimplex.weights_convexCombPair, ← add_smul, sub_add_cancel, one_smul]

/-- The homotopy between adjacent realized cofaces. -/
def slide (i : Fin (n + 1)) :
    (face.{u} i.castSucc).hom.Homotopy (face i.succ).hom where
  toFun p := (coords _).symm
    (blend (coords _ ((face i.castSucc).hom p.2)) (coords _ ((face i.succ).hom p.2)) p.1)
  continuous_toFun := by fun_prop
  map_zero_left x := by rw [blend_zero, Homeomorph.symm_apply_apply]
  map_one_left x := by rw [blend_one, Homeomorph.symm_apply_apply]

theorem slide_fixed (i : Fin (n + 1)) (t : I) {x : ambient.{u} n}
    (e : face i.castSucc x = face i.succ x) : slide i (t, x) = face i.castSucc x := by
  change (coords _).symm (blend (coords _ (face i.castSucc x)) (coords _ (face i.succ x)) t) = _
  rw [← e, blend_self, Homeomorph.symm_apply_apply]

theorem adjacent_index (i j : Fin (n + 1)) (h : j ≠ i) :
    i.castSucc.succAbove j = i.succ.succAbove j := by
  rcases lt_or_gt_of_ne h with he | he
  · rw [Fin.succAbove_castSucc_of_lt _ _ he, Fin.succAbove_succ_of_le _ _ he.le]
  · rw [Fin.succAbove_castSucc_of_le _ _ he.le, Fin.succAbove_succ_of_lt _ _ he]

theorem adjacent_fixed {i : Fin (n + 1)} {x : ambient.{u} n}
    (h : (coords n x).weights i = 0) : face i.castSucc x = face i.succ x := by
  apply (coords _).injective
  change coords _ (inclusion _ (facet _ x)) = coords _ (inclusion _ (facet _ x))
  rw [coords_facet, coords_facet]
  refine StdSimplex.ext (Finsupp.mapDomain_congr rfl fun j hj ↦ adjacent_index i j ?_)
  intro e
  exact (Finsupp.mem_support_iff.mp hj) (e.symm ▸ h)

private theorem slide_missing {i j : Fin (n + 1)} {x : ambient.{u} n}
    (h : (coords n x).weights j = 0) (e : j ≠ i) (t : I) :
    slide i (t, x) ∈ Set.range (face (i.castSucc.succAbove j)) := by
  let k := i.castSucc.succAbove j
  have hk : (coords _ (slide i (t, x))).weights k = 0 := by
    change (coords _ ((coords _).symm (blend (coords _ (inclusion _ (facet i.castSucc x)))
      (coords _ (inclusion _ (facet i.succ x))) t))).weights k = 0
    rw [Homeomorph.apply_symm_apply, blend, StdSimplex.weights_convexCombPair, add_apply,
      smul_apply, smul_apply, coords_facet, coords_facet, StdSimplex.weights_map,
      StdSimplex.weights_map, Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective,
      show k = i.succ.succAbove j from adjacent_index i j e,
      Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective, h,
      smul_zero, smul_zero, add_zero]
  obtain ⟨p, hp⟩ := (mem_face_iff k _).mpr hk
  refine ⟨(coords n).symm p, (coords _).injective ?_⟩
  change coords _ (inclusion _ (facet k ((coords n).symm p))) = _
  rw [coords_facet, Homeomorph.apply_symm_apply, hp]

/-- On the boundary, interpolation fixes the point or stays in
a face different from both selected faces. -/
theorem slide_boundary (i : Fin (n + 1)) (t : I) (a : shell.{u} n) :
    slide i (t, inclusion n a) = face i.castSucc (inclusion n a) ∨
    ∃ k, k ≠ i.castSucc ∧ k ≠ i.succ ∧ slide i (t, inclusion n a) ∈ Set.range (face k) := by
  have hx : inclusion n a ∈ Set.range (inclusion n) := Set.mem_range_self a
  rw [range_inclusion] at hx
  obtain ⟨j, hj⟩ := hx
  obtain rfl | hji := eq_or_ne j i
  · exact Or.inl (slide_fixed _ _ (adjacent_fixed hj))
  · exact Or.inr ⟨_, Fin.succAbove_ne _ j,
      by rw [adjacent_index i j hji]; exact Fin.succAbove_ne _ _, slide_missing hj hji t⟩

end EtaleHomotopy.Singular
