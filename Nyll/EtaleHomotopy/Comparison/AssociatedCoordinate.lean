/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Comparison.AssociatedChart

/-!
# Coordinates in the associated sheaf

The distinguished section identifies points in a torsor with group
elements. The coordinate is a locally constant function, and right
translation multiplies it on the right.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PrincipalFibration.Associated

open Labels RightSpace

variable {X : SimplicialObject Scheme.{u}} {G : Type u} [Group G]
  (P : PrincipalFibration G X) {U : SimplicialHypercover X}
  (e : P.descent.Frame U.augmentation) {V : EtaleOpen X} (p : V ⟶ U.vertexOpen)

/-- The coordinate measuring the difference from the distinguished section. -/
def coordinate : Labels (domain P V) G :=
  difference P.principal (base P V ≫ p.left ≫ e.s) (vertex P p)
    ((Category.assoc _ _ _).trans
      ((congrArg (base P V ≫ ·) (section_over P e p).symm).trans (vertex_over P p).symm))

theorem coordinate_shift :
    (P.level (op ⦋0⦌)).shift (base P V ≫ p.left ≫ e.s) (coordinate P e p) =
      vertex P p :=
  shift_difference P.principal _ _ _

theorem coordinate_origin :
    pull (origin P e p) (coordinate P e p) = 1 := by
  apply P.principal.free (p.left ≫ e.s)
  have h := congrArg (origin P e p ≫ ·) (coordinate_shift P e p)
  erw [comp_shift, origin_base_assoc, origin_vertex] at h
  exact h.trans ((P.level (op ⦋0⦌)).shift_one _).symm

theorem coordinate_act (g : G) :
    pull (act P V g) (coordinate P e p) = coordinate P e p * LocallyConstant.const _ g := by
  apply P.principal.free (base P V ≫ p.left ≫ e.s)
  have h := congrArg (act P V g ≫ ·) (coordinate_shift P e p)
  erw [comp_shift, act_base_assoc, act_vertex] at h
  let R := P.level (op ⦋0⦌)
  exact h.trans ((congrArg (· ≫ R.act g) (coordinate_shift P e p).symm).trans
    (R.shift_act _ _ g))

/-- Every point is the translate of the origin by its coordinate. -/
theorem origin_act (z : domain P V) :
    act P V (coordinate P e p z) (origin P e p (base P V z)) = z := by
  let a := coordinate P e p
  let g := a z
  let i := (Labels.part a g).ι
  have h : i ≫ base P V ≫ origin P e p ≫ act P V g = i := by
    apply vertex_ext P p
    · rw [Category.assoc, Category.assoc, Category.assoc, act_base, origin_base,
        Category.comp_id]
    · have k := congrArg (i ≫ ·) (coordinate_shift P e p)
      change i ≫ (P.level (op ⦋0⦌)).shift (base P V ≫ p.left ≫ e.s) a = _ at k
      erw [comp_shift, pull_part, shift_const] at k
      rw [Category.assoc, Category.assoc, Category.assoc, act_vertex,
        ← Category.assoc (origin P e p), origin_vertex]
      rw [Category.assoc i _ ((P.level (op ⦋0⦌)).act g),
        Category.assoc (base P V)] at k
      exact k
  exact congrArg (fun f : (Labels.part a g : Scheme.{u}) ⟶ domain P V ↦ f ⟨z, rfl⟩) h

end EtaleHomotopy.PrincipalFibration.Associated
