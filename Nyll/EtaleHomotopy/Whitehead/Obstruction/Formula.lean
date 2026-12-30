/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Alternating
public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Exchange
public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Filler

/-!
# The obstruction formula for the boundary of a simplex

Pass from the faces of the first boundary to those of the second in
order. At step i, record the discrepancy on the free face of the mixed
horn. Consecutive discrepancies add to the prescribed change on the
earlier face. Hence the alternating sum is the first obstruction exactly
when the last missing face can be filled.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead.Obstruction

open Singular

variable {k : ℕ} {Z : TopCat.{u}} {x y : layer k Z _⦋k + 3⦌}

private theorem pushFace_congr {j : Fin (k + 4)} {u v u' v' : S Z _⦋k + 2⦌}
    {hu : Matching (actual ((layer k Z).δ j x)) u}
    {hv : Matching (actual ((layer k Z).δ j x)) v}
    {hu' : Matching (actual ((layer k Z).δ j x)) u'}
    {hv' : Matching (actual ((layer k Z).δ j x)) v'}
    (a : u = u') (b : v = v') : pushFace x j u v hu hv = pushFace x j u' v' hu' hv' := by
  subst u' v'
  rfl

/-- The discrepancy at the free face of a mixed horn. -/
def discrepancy (e : SameIntersections x y) (j : Fin (k + 4)) :
    (coefficients k Z).fiber x :=
  pushFace x j (actual ((layer k Z).δ j x)) ((S Z).δ j (mixed e j))
    (fun _ ↦ rfl) (mixed_matching e j j)

/-- The obstruction at a single simplex, measured on the zeroth face. -/
def obstructionValue (x : layer k Z _⦋k + 3⦌) : (coefficients k Z).fiber x :=
  discrepancy (sameIntersections_refl x) 0

/-- The prescribed change on one face, transported to the initial vertex. -/
def changeAt (e : SameIntersections x y) (j : Fin (k + 4)) : (coefficients k Z).fiber x :=
  (coefficients k Z).transport (SimplexCategory.δ j) (y := x) rfl (faceDifference (e j))

theorem discrepancy_add (e : SameIntersections x y) (i : Fin (k + 3)) :
    discrepancy e i.castSucc + discrepancy e i.succ = changeAt e i.castSucc := by
  have h₁ : discrepancy e i.succ =
      pushFace x i.succ ((S Z).δ i.succ (mixed e i.castSucc))
        ((S Z).δ i.succ (mixed e i.succ)) (mixed_matching e _ _) (mixed_matching e _ _) :=
    pushFace_congr (mixed_gt e _ _ Fin.castSucc_lt_succ).symm rfl
  rw [h₁, ← pushFace_exchange e i, discrepancy]
  erw [pushFace_add]
  change _ = pushFace x i.castSucc (actual ((layer k Z).δ i.castSucc x))
    (actual ((layer k Z).δ i.castSucc y)) (fun _ ↦ rfl) (e _).matching
  exact pushFace_congr rfl (mixed_lt e _ _ Fin.castSucc_lt_succ)

theorem discrepancy_last (e : SameIntersections x y) :
    discrepancy e (Fin.last _) = changeAt e (Fin.last _) ↔
      ∃ u : S Z _⦋k + 3⦌, (includeSingular k Z).app _ u = y := by
  let j : Fin (k + 4) := Fin.last _
  let w := mixed e j
  have h := pushFace_add x j (actual ((layer k Z).δ j x)) (actual ((layer k Z).δ j y))
    (fun _ ↦ rfl) (e j).matching ((S Z).δ j w) (mixed_matching e j j)
  change changeAt e j + _ = discrepancy e j at h
  rw [← h, add_eq_left]
  exact pushFace_eq_zero_iff_lift e j w
    (fun i hi ↦ mixed_lt e j i (lt_of_le_of_ne (Fin.le_last _) hi)) (mixed_matching e j j)

theorem obstructionValue_iff (e : SameIntersections x y) :
    obstructionValue x = ∑ i : Fin (k + 4), (-1 : ℤ) ^ i.val • changeAt e i ↔
      ∃ u : S Z _⦋k + 3⦌, (includeSingular k Z).app _ u = y := by
  have h : obstructionValue x = discrepancy e 0 := by
    unfold obstructionValue discrepancy
    exact pushFace_congr rfl (congrArg ((S Z).δ 0) (mixed_zero e).symm)
  rw [h, alternating_iff _ _ (discrepancy_add e), discrepancy_last]

theorem obstructionValue_zero_iff (x : layer k Z _⦋k + 3⦌) :
    obstructionValue x = 0 ↔ ∃ u : S Z _⦋k + 3⦌, (includeSingular k Z).app _ u = x :=
  pushFace_eq_zero_iff_lift (sameIntersections_refl x) 0 _
    (fun j hj ↦ mixed_gt _ _ j (Fin.pos_of_ne_zero hj)) (mixed_matching _ _ _)

end EtaleHomotopy.Whitehead.Obstruction
