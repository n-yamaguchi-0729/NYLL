/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.ClassMap

/-!
# Evaluating normalized local cochains

Evaluation identifies the differential with the alternating sum of face
values transported to the top simplex. It also computes simplicial pullback
and changes of local coefficients.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} (L : LocalSystem X Ab.{u}) {n : ℕ}

/-- Value of a normalized cochain at a specified simplex. -/
def normalizedEval (x : X _⦋n⦌) : L.normalizedCochains.X n →+ L.fiber x :=
  (L.includeNormalized.f n ≫ L.eval x).hom

theorem normalizedEval_degenerate (v : L.normalizedCochains.X n)
    (x : X _⦋n⦌) (h : x ∈ X.degenerate n) : L.normalizedEval x v = 0 :=
  v.property x h

theorem normalizedEval_ext {v w : L.normalizedCochains.X n}
    (h : ∀ x : X _⦋n⦌, L.normalizedEval x v = L.normalizedEval x w) : v = w :=
  Subtype.ext (L.cochain_ext h)

theorem normalizedEval_ext_of_nonDegenerate {v w : L.normalizedCochains.X n}
    (h : ∀ x ∈ X.nonDegenerate n, L.normalizedEval x v = L.normalizedEval x w) :
    v = w :=
  (L.normalizedGroupEquiv n).injective (funext fun x ↦ h x.val x.property)

/-- Assemble a normalized cochain from explicit simplex values. -/
def normalizedOfValues (v : ∀ x : X _⦋n⦌, L.fiber x)
    (h : ∀ x ∈ X.degenerate n, v x = 0) : L.normalizedCochains.X n :=
  ⟨L.cochainOfValues v, fun x hx ↦ (L.eval_cochainOfValues v x).trans (h x hx)⟩

theorem normalizedEval_ofValues (v : ∀ x : X _⦋n⦌, L.fiber x)
    (h : ∀ x ∈ X.degenerate n, v x = 0) (x : X _⦋n⦌) :
    L.normalizedEval x (L.normalizedOfValues v h) = v x :=
  L.eval_cochainOfValues v x

/-- The differential evaluated on a simplex, with transport to the common fiber. -/
theorem normalizedEval_d (v : L.normalizedCochains.X n) (x : X _⦋n + 1⦌) :
    L.normalizedEval x (L.normalizedCochains.d n (n + 1) v) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        L.transport (SimplexCategory.δ i) (y := x) rfl (L.normalizedEval (X.δ i x) v) := by
  let ev : (L.sections ⦋n⦌ ⟶ L.fiber x) →+ L.fiber x :=
    AddMonoidHom.mk' (fun g ↦ g v.val) (fun _ _ ↦ rfl)
  have h := congrArg ev (L.cochains_d_eval x)
  rw [map_sum] at h
  refine h.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [map_zsmul]
  rfl

/-- The cocycle equation need only be checked on nondegenerate simplices. -/
theorem mem_normalizedCocycles_iff (v : L.normalizedCochains.X n) :
    v ∈ L.normalizedCocycles n ↔ ∀ x ∈ X.nonDegenerate (n + 1),
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        L.transport (SimplexCategory.δ i) (y := x) rfl (L.normalizedEval (X.δ i x) v) = 0 := by
  change L.normalizedCochains.d n (n + 1) v = 0 ↔ _
  constructor
  · intro h x _
    rw [← L.normalizedEval_d, h, map_zero]
  · intro h
    exact L.normalizedEval_ext_of_nonDegenerate fun x hx ↦
      (L.normalizedEval_d v x).trans ((h x hx).trans (map_zero _).symm)

/-- Pullback evaluates by mapping the simplex to the original base. -/
theorem normalizedEval_pull (f : Y ⟶ X) (v : L.normalizedCochains.X n) (y : Y _⦋n⦌) :
    (L.pullback f).normalizedEval y ((normalizedCochainsMap (L.pull f)).f n v) =
      L.normalizedEval (f.app _ y) v :=
  ConcreteCategory.congr_hom (L.pullSections_eval f y) v.val

/-- A map of coefficients acts by the corresponding map on the fiber. -/
theorem normalizedEval_change {M : LocalSystem X Ab.{u}} (a : L ⟶ M)
    (v : L.normalizedCochains.X n) (x : X _⦋n⦌) :
    M.normalizedEval x ((normalizedCochainsMap (changeMap a)).f n v) =
      a.hom.app (op (X.elementsMk _ x)) (L.normalizedEval x v) :=
  ConcreteCategory.congr_hom (change_eval a x) v.val

end EtaleHomotopy.LocalSystem
