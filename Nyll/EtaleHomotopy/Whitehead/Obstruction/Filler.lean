/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Exchange.Horn
public import Nyll.EtaleHomotopy.Whitehead.Low.CoskeletonFaces
public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Mixed
public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Push

/-!
# The missing face of a singular horn

Vanishing of the pushed difference allows a single face to be replaced
without changing the others. Conversely, any two fillers of the same
horn have relatively homotopic missing faces.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead.Obstruction

open Singular

variable {k : ℕ} {Z : TopCat.{u}} {x y : layer k Z _⦋k + 3⦌}

theorem actual_face (t : S Z _⦋k + 3⦌) (j : Fin (k + 4)) :
    actual ((layer k Z).δ j ((includeSingular k Z).app _ t)) = (S Z).δ j t := by
  rw [← SSet.δ_naturality_apply, actual_include]

theorem pushFace_eq_zero_iff_lift (e : SameIntersections x y) (i : Fin (k + 4))
    (t : S Z _⦋k + 3⦌) (h : ∀ j, j ≠ i → (S Z).δ j t = actual ((layer k Z).δ j y))
    (ht : Matching (actual ((layer k Z).δ i x)) ((S Z).δ i t)) :
    pushFace x i (actual ((layer k Z).δ i y)) ((S Z).δ i t) (e i).matching ht = 0 ↔
      ∃ u : S Z _⦋k + 3⦌, (includeSingular k Z).app _ u = y := by
  rw [pushFace_eq_zero]
  constructor
  · intro H
    let a := actual ((layer k Z).δ i y)
    have g : Matching a ((S Z).δ i t) := (e i).matching.symm.trans ht
    have hd := (difference_eq_zero a _ g (Singular.vertex a) rfl g.vertex_eq.symm).mpr H
    obtain ⟨u, hi, hj⟩ := replace_face a _ g _ _ _ hd t i rfl
    refine ⟨u, coskeleton_faces_ext fun j ↦ ?_⟩
    have eq : (S Z).δ j u = actual ((layer k Z).δ j y) := by
      obtain rfl | ne := eq_or_ne j i
      · exact hi
      · exact (hj j ne).trans (h j ne)
    rw [← SSet.δ_naturality_apply, eq, include_actual]
  · rintro ⟨u, rfl⟩
    rw [actual_face]
    have g : Matching ((S Z).δ i u) ((S Z).δ i t) := by
      rw [← actual_face u i]
      exact (e i).matching.symm.trans ht
    exact relative_of_horn u t i (fun j hj ↦ ((h j hj).trans (actual_face u j)).symm) g

end EtaleHomotopy.Whitehead.Obstruction
