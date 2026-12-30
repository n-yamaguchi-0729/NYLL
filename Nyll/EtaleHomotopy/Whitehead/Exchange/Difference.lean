/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Exchange.Simplex

/-!
# Differences of matching singular simplices

Use the first vertex to mark the common boundary. A difference is zero
precisely when the two simplices are relatively homotopic, and every
class is realized with either one of the two fillings fixed.
-/

@[expose] public section

noncomputable section

open CategoryTheory Convexity
open scoped Simplicial

universe u

namespace EtaleHomotopy.Singular

open Cell

variable {n : ℕ} {Z : TopCat.{u}}

theorem face_initial {i : Fin (n + 2)} (hi : i ≠ 0) :
    face.{u} i (initial n) = initial (n + 1) := by
  apply (coords _).injective
  change coords _ (inclusion _ (facet i (initial n))) = _
  rw [coords_facet, initial, initial, Homeomorph.apply_symm_apply,
    Homeomorph.apply_symm_apply, StdSimplex.map_single, Fin.succAbove_of_castSucc_lt,
    Fin.castSucc_zero]
  rw [Fin.castSucc_zero]
  exact lt_of_le_of_ne (Fin.zero_le _) hi.symm

/-- The first vertex viewed as a point of the boundary. -/
def mark (n : ℕ) : shell.{u} (n + 1) := facet 1 (initial n)

theorem inclusion_mark : inclusion (n + 1) (mark.{u} n) = initial (n + 1) :=
  face_initial (i := 1) one_ne_zero

theorem realize_mark (x : S Z _⦋n + 1⦌) :
    realize x (inclusion (n + 1) (mark n)) = vertex x := by
  rw [inclusion_mark, realize_vertex]

theorem Matching.vertex_eq {x y : S Z _⦋n + 1⦌} (e : Matching x y) : vertex x = vertex y :=
  (realize_mark x).symm.trans ((ConcreteCategory.congr_hom e.boundary (mark n)).trans
    (realize_mark y))

/-- The difference in the fiber at the specified first vertex. -/
def difference (x y : S Z _⦋n + 1⦌) (e : Matching x y) (z : Z)
    (hx : vertex x = z) (hy : vertex y = z) : Difference.Fiber (n + 1) Z z :=
  Difference.diff (mark n) (realize x) (realize y) e.boundary z
    ((realize_mark x).trans hx) ((realize_mark y).trans hy)

variable [Nontrivial (Fin (n + 1))]

theorem difference_add (x y t : S Z _⦋n + 1⦌) (e : Matching x y) (e' : Matching y t)
    (z : Z) (hx : vertex x = z) (hy : vertex y = z) (ht : vertex t = z) :
    difference x y e z hx hy + difference y t e' z hy ht =
      difference x t (e.trans e') z hx ht :=
  Difference.diff_add (mark n) _ _ _ e.boundary e'.boundary z
    ((realize_mark x).trans hx) ((realize_mark y).trans hy) ((realize_mark t).trans ht)

theorem difference_refl (x : S Z _⦋n + 1⦌) (z : Z) (hx : vertex x = z) :
    difference x x (fun _ ↦ rfl) z hx hx = 0 :=
  Difference.diff_refl (mark n) _ z ((realize_mark x).trans hx)

theorem difference_symm (x y : S Z _⦋n + 1⦌) (e : Matching x y) (z : Z)
    (hx : vertex x = z) (hy : vertex y = z) :
    difference y x e.symm z hy hx = -difference x y e z hx hy :=
  Difference.diff_symm (mark n) _ _ e.boundary z ((realize_mark x).trans hx)
    ((realize_mark y).trans hy)

theorem difference_eq_zero (x y : S Z _⦋n + 1⦌) (e : Matching x y) (z : Z)
    (hx : vertex x = z) (hy : vertex y = z) :
    difference x y e z hx hy = 0 ↔ (realize x).hom.HomotopicRel (realize y).hom
      (Set.range (inclusion (n + 1))) :=
  Difference.diff_eq_zero (mark n) _ _ e.boundary z ((realize_mark x).trans hx)
    ((realize_mark y).trans hy)

/-- Prescribe the difference from a given singular simplex while
leaving its boundary fixed. -/
theorem exists_difference (y : S Z _⦋n + 1⦌) (z : Z) (hy : vertex y = z)
    (v : Difference.Fiber (n + 1) Z z) :
    ∃ x : S Z _⦋n + 1⦌, ∃ e : Matching x y, ∃ hx : vertex x = z,
      difference x y e z hx hy = v := by
  obtain ⟨g, e, hg, hd⟩ := Difference.exists_diff (mark n) (realize y) z
    ((realize_mark y).trans hy) v
  obtain ⟨x, rfl⟩ : ∃ x, realize x = g := ⟨simplex g, realize_simplex g⟩
  have he := matching_of_boundary e
  exact ⟨x, he, he.vertex_eq.trans hy, hd⟩

end EtaleHomotopy.Singular
