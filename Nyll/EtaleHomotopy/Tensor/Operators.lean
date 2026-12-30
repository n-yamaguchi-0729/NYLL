/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd

/-!
# Finite sets of pairs of simplex operators

For the right adjoint to tensoring with a finite simplicial set K,
it suffices to use the nondegenerate simplices of Δ[s] × K. Their
number is finite. Every pair factors through one of them.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

open MonoidalCategory

/-- A nondegenerate pair consisting of an operator with source `s`
in the opposite simplex category and a simplex of `K`. -/
abbrev TensorCell (s : SimplexCategoryᵒᵖ) (K : SSet.{u}) :=
  (SSet.stdSimplex.obj s.unop ⊗ K).N

namespace TensorCell

variable {s t : SimplexCategoryᵒᵖ} {K : SSet.{u}}

/-- Target of the operator in the opposite simplex category. -/
abbrev target (x : TensorCell s K) := op ⦋x.dim⦌

/-- First coordinate as an operator. -/
def arrow (x : TensorCell s K) : s ⟶ target x :=
  (SSet.stdSimplex.objEquiv x.simplex.1).op

/-- The simplex of the second factor. -/
def label (x : TensorCell s K) : K.obj (target x) := x.simplex.2

/-- Every operator with a label is obtained by applying a further operator
to one of the nondegenerate pairs. -/
theorem exists_factor (a : s ⟶ t) (b : K.obj t) :
    ∃ (x : TensorCell s K) (d : target x ⟶ t),
      a = arrow x ≫ d ∧ b = K.map d (label x) := by
  let L := SSet.stdSimplex.obj s.unop ⊗ K
  let z : L _⦋t.unop.len⦌ := (SSet.stdSimplex.objEquiv.symm a.unop, b)
  obtain ⟨n, c, _, y, h⟩ := L.exists_nonDegenerate z
  let x : TensorCell s K := SSet.N.mk y.val y.property
  refine ⟨x, c.op, ?_, congrArg Prod.snd h⟩
  have e : SSet.stdSimplex.objEquiv.{u}.symm a.unop =
      (SSet.stdSimplex.obj s.unop).map c.op x.simplex.1 := congrArg Prod.fst h
  erw [SSet.stdSimplex.map_apply] at e
  exact congrArg Quiver.Hom.op (SSet.stdSimplex.objEquiv.symm.injective e)

end TensorCell

end EtaleHomotopy
