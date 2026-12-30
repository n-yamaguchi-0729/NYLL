/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Obstruction.MixedPath
public import Nyll.EtaleHomotopy.Whitehead.Obstruction.Push

/-!
# Transported differences of consecutive mixed fillers

Positive cofaces leave the initial vertex fixed. The zeroth coface
acts by inverse transport along the initial edge, exactly as in the
exchange of the first two faces of a singular simplex.
-/

@[expose] public section

noncomputable section

open CategoryTheory SimplexCategory
open scoped Simplicial

namespace EtaleHomotopy.Whitehead.Obstruction

open Singular (S Matching difference)

universe u

variable {k : ℕ} {Z : TopCat.{u}} {x y : layer k Z _⦋k + 3⦌}

private theorem difference_eqToHom (u v : S Z _⦋k + 2⦌) (h : Matching u v)
    (z t : Z) (hu : Singular.vertex u = z) (hv : Singular.vertex v = z) (e : z = t) :
    (eqToHom (congrArg (Higher.localGroup (k + 2) Z) e))
      (difference u v h z hu hv) = difference u v h t (hu.trans e) (hv.trans e) := by
  subst t
  rfl

private theorem difference_positive (x : layer k Z _⦋k + 3⦌) (j : Fin (k + 4))
    (hj : j ≠ 0) (u v : S Z _⦋k + 2⦌) (h : Matching u v)
    (hu : Singular.vertex u = vertex ((layer k Z).δ j x))
    (hv : Singular.vertex v = vertex ((layer k Z).δ j x)) :
    ((coefficients k Z).transport (δ j) (y := x) rfl)
      (difference u v h (vertex ((layer k Z).δ j x)) hu hv) = difference u v h (vertex x)
        (hu.trans (vertex_δ x j hj)) (hv.trans (vertex_δ x j hj)) := by
  rw [transport_δ _ _ hj]
  exact difference_eqToHom _ _ h _ _ hu hv (vertex_δ x j hj)

/-- Consecutive mixed fillers have the same pushed difference on
the two exchanged faces. -/
theorem pushFace_exchange (e : SameIntersections x y) (i : Fin (k + 3)) :
    pushFace x i.castSucc ((S Z).δ i.castSucc (mixed e i.castSucc))
      ((S Z).δ i.castSucc (mixed e i.succ)) (mixed_matching e _ _) (mixed_matching e _ _) =
    pushFace x i.succ ((S Z).δ i.succ (mixed e i.castSucc))
      ((S Z).δ i.succ (mixed e i.succ)) (mixed_matching e _ _) (mixed_matching e _ _) := by
  unfold pushFace
  erw [difference_positive x _ i.succ_ne_zero]
  obtain rfl | hi := eq_or_ne i 0
  · erw [Fin.castSucc_zero, transport_δ_zero]
    exact Singular.exchange_zero _ _ _ _ (mixed_rest e 0) _ _ _ _ _ _ (initialPath x)
      (mixed_initialPath e)
  · have he : i.castSucc ≠ 0 := by
      intro h
      exact hi (Fin.castSucc_injective _ (h.trans Fin.castSucc_zero.symm))
    erw [difference_positive x _ he]
    exact Singular.exchange_of_ne_zero _ _ i hi _ _ (mixed_rest e i) _ _ _ _ _

end EtaleHomotopy.Whitehead.Obstruction
