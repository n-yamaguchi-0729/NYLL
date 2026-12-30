/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Exchange.Edges

/-!
# Independence of the horn filler

Interpolate to a neighboring face on which the two fillers agree.
This deforms the two missing faces through pairs with common boundary
to the same singular simplex. Hence they are relatively homotopic and
their difference vanishes.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial unitInterval

universe u

namespace EtaleHomotopy.Singular

open Cell

variable {n : ℕ} {Z : TopCat.{u}}

/-- Two fillers of one horn are relatively homotopic on the missing face. -/
theorem relative_of_horn (u v : S Z _⦋n + 2⦌) (i : Fin (n + 3))
    (h : ∀ j, j ≠ i → (S Z).δ j u = (S Z).δ j v)
    (e : Matching ((S Z).δ i u) ((S Z).δ i v)) :
    (realize ((S Z).δ i u)).hom.HomotopicRel (realize ((S Z).δ i v)).hom
      (Set.range (inclusion (n + 1))) := by
  revert h e
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · intro h e
    let j : Fin (n + 2) := 0
    have hj : j.castSucc = 0 := Fin.castSucc_zero
    refine Difference.relative_of_deformation (slideMap u j) (slideMap v j)
      (slideMap_boundary u v j e (fun k hk _ ↦ h k (hj ▸ hk))) ?_
    rw [h _ j.succ_ne_zero]
    exact ContinuousMap.HomotopicRel.refl _
  · intro h _
    have he := h _ (Fin.castSucc_lt_succ (i := j)).ne
    have ha : Matching ((S Z).δ j.castSucc u) ((S Z).δ j.castSucc v) :=
      fun l ↦ congrArg ((S Z).δ l) he
    refine Difference.relative_of_deformation (slideMap u j).symm (slideMap v j).symm
      (fun t a ↦ slideMap_boundary u v j ha (fun k _ hk ↦ h k hk) (σ t) a) ?_
    rw [he]
    exact ContinuousMap.HomotopicRel.refl _

/-- The difference of the missing faces is independent of the filler. -/
theorem difference_eq_zero_of_horn [Nontrivial (Fin (n + 1))]
    (u v : S Z _⦋n + 2⦌) (i : Fin (n + 3))
    (h : ∀ j, j ≠ i → (S Z).δ j u = (S Z).δ j v)
    (e : Matching ((S Z).δ i u) ((S Z).δ i v))
    (z : Z) (hu : vertex ((S Z).δ i u) = z) (hv : vertex ((S Z).δ i v) = z) :
    difference _ _ e z hu hv = 0 :=
  (difference_eq_zero _ _ e z hu hv).mpr (relative_of_horn u v i h e)

end EtaleHomotopy.Singular
