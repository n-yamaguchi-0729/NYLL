/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Simplicial

/-!
# Evaluation of simplicial cochains

We identify the terms of the cochain complex with the products over
simplices and compute the coboundary and pullback on individual simplices.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe w t u v s

namespace EtaleHomotopy

variable {A : Type s} [Category.{v} A] [Preadditive A] [HasProducts.{u} A] (M : A)

variable (X : SSet.{u})

/-- Evaluation of an `n`-cochain on an `n`-simplex. -/
noncomputable def cochainEval {n : ℕ} (x : X _⦋n⦌) :
    ((simplicialCochains M).obj (op X)).X n ⟶ M :=
  (X.ιChainComplex (R := op M) x).unop

/-- Evaluation at every simplex gives a fan over the copies of `M`. -/
noncomputable def cochainFan (n : ℕ) : Fan (fun _ : X _⦋n⦌ ↦ M) :=
  Fan.mk _ (cochainEval M X)

/-- The `n`-cochains are the product of copies of `M` indexed by the
`n`-simplices of `X`. -/
noncomputable def cochainFanIsLimit (n : ℕ) : IsLimit (cochainFan M X n) := by
  let h := X.isColimitChainComplexXCofan (op M) n
  refine Fan.IsLimit.mk _ (fun s ↦ (Cofan.IsColimit.desc h
    (fun x ↦ (s.proj x).op)).unop) ?_ ?_
  · intro s x
    exact congrArg Quiver.Hom.unop (Cofan.IsColimit.fac h (fun y ↦ (s.proj y).op) x)
  · intro s f hf
    refine Quiver.Hom.op_inj (h.hom_ext fun x ↦ ?_)
    exact (congrArg Quiver.Hom.op (hf x.as)).trans
      (Cofan.IsColimit.fac h (fun y ↦ (s.proj y).op) x.as).symm

/-- The coboundary evaluated on a simplex is the alternating sum of the
evaluations on its faces. -/
theorem simplicialCochains_d_eval {n : ℕ} (x : X _⦋n + 1⦌) :
    ((simplicialCochains M).obj (op X)).d n (n + 1) ≫ cochainEval M X x =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • cochainEval M X (X.δ i x) := by
  refine (congrArg Quiver.Hom.unop (X.ιChainComplex_d (op M) x)).trans ?_
  rw [unop_sum]
  exact Finset.sum_congr rfl fun i _ ↦ unop_zsmul _ _ _

variable {X}

/-- Pullback evaluates by applying the simplicial map to the simplex. -/
@[reassoc]
theorem simplicialCochains_map_eval {Y : SSet.{u}} (f : X ⟶ Y)
    {n : ℕ} (x : X _⦋n⦌) :
    ((simplicialCochains M).map f.op).f n ≫ cochainEval M X x =
      cochainEval M Y (f.app _ x) :=
  congrArg Quiver.Hom.unop (SSet.ι_chainComplexMap_f X Y f (op M) x)

end EtaleHomotopy
