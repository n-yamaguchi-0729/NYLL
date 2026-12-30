/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Bisimplicial.Operators
public import Mathlib.Algebra.Homology.Opposite

/-!
# Representing the cochains of a restricted diagram

For a simplicial object `D` of an indexing category, the terms of the
chains on the operators into `D` represent evaluation at the corresponding
object of `D`. Their boundary induces the alternating cochain differential.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Bisimplicial

variable {J : Type} [SmallCategory J] (D : SimplicialObject J) (R : Ab.{u + 1})

/-- The presheaf of simplicial sets represented in degree `n` by `D[n]`. -/
abbrev operatorPresheaf : Jᵒᵖ ⥤ SSet.{0} :=
  coyoneda ⋙ (Functor.whiskeringLeft _ _ (Type 0)).obj D

/-- Chains of operators with coefficients in an abelian group. -/
abbrev operatorChains : Jᵒᵖ ⥤ ChainComplex Ab.{u + 1} ℕ :=
  operatorPresheaf D ⋙ (SSet.chainComplexFunctor.{0} Ab.{u + 1}).obj R

/-- The degree-`n` chains of the presheaf of operators. -/
abbrev operatorTerm (n : ℕ) : Jᵒᵖ ⥤ Ab.{u + 1} :=
  operatorChains D R ⋙ HomologicalComplex.eval _ _ n

/-- The boundary between successive terms. -/
def operatorBoundary (n : ℕ) : operatorTerm D R (n + 1) ⟶ operatorTerm D R n :=
  Functor.whiskerLeft (operatorChains D R) (HomologicalComplex.dNatTrans _ _ (n + 1) n)

variable {n : ℕ} {j k : J}

/-- The summand indexed by one operator. -/
abbrev operatorι (a : j ⟶ D _⦋n⦌) : R ⟶ (operatorTerm D R n).obj (op j) :=
  (operators D j).ιChainComplex a

@[reassoc]
theorem operatorι_map (a : j ⟶ D _⦋n⦌) (f : k ⟶ j) :
    operatorι D R a ≫ (operatorTerm D R n).map f.op = operatorι D R (f ≫ a) :=
  SSet.ι_chainComplexMap_f _ _ ((operatorPresheaf D).map f.op) R a

variable {R} {F : Jᵒᵖ ⥤ Ab.{u + 1}} (g : R ⟶ F.obj (op (D _⦋n⦌)))

/-- Send an operator to the restriction of the chosen section. -/
def operatorLift : operatorTerm D R n ⟶ F where
  app j := Sigma.desc fun a : j.unop ⟶ D _⦋n⦌ ↦ g ≫ F.map a.op
  naturality {j k} f := by
    apply SSet.chainComplex_hom_ext
    intro a
    change operatorι D R (show j.unop ⟶ D _⦋n⦌ from a) ≫
      (operatorTerm D R n).map f.unop.op ≫ _ = _ ≫ _ ≫ F.map f
    erw [operatorι_map_assoc, ← Category.assoc, Sigma.ι_comp_desc,
      Sigma.ι_comp_desc, Category.assoc, ← F.map_comp]
    rfl

theorem operatorι_lift (a : j ⟶ D _⦋n⦌) :
    operatorι D R a ≫ (operatorLift D g).app (op j) = g ≫ F.map a.op :=
  Sigma.ι_comp_desc _ _

variable (R) (n) (F)

/-- Evaluation at the identity identifies maps to the presheaf with sections. -/
def operatorHomEquiv :
    (operatorTerm D R n ⟶ F) ≃ (R ⟶ F.obj (op (D _⦋n⦌))) where
  toFun f := operatorι D R (𝟙 (D _⦋n⦌)) ≫ f.app _
  invFun g := operatorLift D g
  left_inv f := by
    apply NatTrans.ext
    funext j
    apply SSet.chainComplex_hom_ext
    intro a
    let b : j.unop ⟶ D _⦋n⦌ := a
    change operatorι D R b ≫ (operatorLift D (operatorι D R (𝟙 (D _⦋n⦌)) ≫
      f.app (op (D _⦋n⦌)))).app (op j.unop) = operatorι D R b ≫ f.app (op j.unop)
    erw [operatorι_lift, Category.assoc, ← f.naturality b.op,
      operatorι_map_assoc D R (𝟙 _) b,
      Category.comp_id]
  right_inv g := by
    change operatorι D R (𝟙 (D _⦋n⦌)) ≫ (operatorLift D g).app (op (D _⦋n⦌)) = g
    rw [operatorι_lift, op_id, F.map_id, Category.comp_id]

/-- Alternating cochains of the diagram restricted to `D`. -/
abbrev operatorCochains : CochainComplex Ab.{u + 1} ℕ :=
  ((alternatingFaceMapComplex _).obj (D ⋙ F.rightOp)).unop

theorem operatorCochains_d :
    (operatorCochains D F).d n (n + 1) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • F.map (D.δ i).op := by
  change (((alternatingFaceMapComplex _).obj (D ⋙ F.rightOp)).d (n + 1) n).unop = _
  rw [alternatingFaceMapComplex_obj_d, AlternatingFaceMapComplex.objD, unop_sum]
  rfl

theorem operatorHomEquiv_zero : operatorHomEquiv D R n F 0 = 0 := by
  change operatorι D R (𝟙 (D _⦋n⦌)) ≫ (0 : _ ⟶ F.obj (op (D _⦋n⦌))) = 0
  rw [comp_zero]

/-- The differential under the representing equivalence. -/
theorem operatorHomEquiv_boundary (f : operatorTerm D R n ⟶ F) :
    operatorHomEquiv D R (n + 1) F (operatorBoundary D R n ≫ f) =
      operatorHomEquiv D R n F f ≫ (operatorCochains D F).d n (n + 1) := by
  let j := D _⦋n + 1⦌
  let S := operators D j
  change S.ιChainComplex (𝟙 j) ≫ (S.chainComplex R).d (n + 1) n ≫ f.app (op j) = _
  erw [SSet.ιChainComplex_d_assoc, Preadditive.sum_comp, operatorCochains_d, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  erw [Preadditive.zsmul_comp, Preadditive.comp_zsmul]
  refine congrArg (fun x ↦ (-1 : ℤ) ^ i.val • x) ?_
  change operatorι D R (𝟙 j ≫ D.δ i) ≫ _ =
    (operatorι D R (𝟙 (D _⦋n⦌)) ≫ f.app _) ≫ F.map (D.δ i).op
  erw [Category.assoc, ← f.naturality (D.δ i).op, operatorι_map_assoc,
    Category.comp_id, Category.id_comp]

end EtaleHomotopy.Bisimplicial
