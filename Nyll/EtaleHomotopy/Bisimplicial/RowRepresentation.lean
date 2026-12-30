/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Bisimplicial.RowResolution

/-!
# Representation of sections of one row

A map from a horizontal simplex system is prescribed by the summands
indexed by identity operators. The vertical naturality of these summands
makes their values a cone over the chosen row.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Bisimplicial

variable (R : Ab.{u + 1}) {p : ℕ} (i : Index)

/-- The summand for the horizontal operator `a`. -/
abbrev rowι (a : i.1 ⟶ op ⦋p⦌) : R ⟶ (rowSystem R p).obj (op i) :=
  (SSet.stdSimplex.{0}.obj i.1.unop).ιChainComplex (SSet.stdSimplex.objEquiv.symm a.unop)

@[reassoc]
theorem rowι_map {j : Index} (a : i.1 ⟶ op ⦋p⦌) (f : j ⟶ i) :
    rowι R i a ≫ (rowSystem R p).map f.op = rowι R j (f.1 ≫ a) :=
  SSet.ι_chainComplexMap_f _ _ (SSet.stdSimplex.map f.1.unop) R
    (SSet.stdSimplex.objEquiv.symm a.unop)

theorem rowSystem_ext {Y : Ab.{u + 1}} {f g : (rowSystem R p).obj (op i) ⟶ Y}
    (h : ∀ a : i.1 ⟶ op ⦋p⦌, rowι R i a ≫ f = rowι R i a ≫ g) : f = g := by
  apply SSet.chainComplex_hom_ext
  intro x
  exact h (SSet.stdSimplex.objEquiv x).op

variable {R} {F : Indexᵒᵖ ⥤ Ab.{u + 1}}

/-- Evaluation on the identity in the horizontal variable. -/
def rowEvaluation (f : rowSystem R p ⟶ F) :
    (Functor.const _).obj R ⟶ (row (op ⦋p⦌)).op ⋙ F where
  app k := rowι R (op ⦋p⦌, k.unop) (𝟙 _) ≫ f.app _
  naturality {k l} b := by
    let u := (row (op ⦋p⦌)).map b.unop
    change 𝟙 _ ≫ _ = (_ ≫ f.app _) ≫ F.map u.op
    erw [Category.id_comp, Category.assoc, ← f.naturality, ← Category.assoc, rowι_map]
    exact congrArg (fun a ↦ rowι R (op ⦋p⦌, l.unop) a ≫ f.app _) (Category.comp_id (𝟙 _)).symm

/-- Change the first index while leaving the second fixed. -/
abbrev toRow (a : i.1 ⟶ op ⦋p⦌) : i ⟶ (row (op ⦋p⦌)).obj i.2 := (a, 𝟙 _)

theorem comp_toRow {j : Index} (f : j ⟶ i) (a : i.1 ⟶ op ⦋p⦌) :
    f ≫ toRow i a = toRow j (f.1 ≫ a) ≫ (row (op ⦋p⦌)).map f.2 :=
  Prod.ext (Category.comp_id _).symm ((Category.comp_id _).trans (Category.id_comp _).symm)

variable (g : (Functor.const _).obj R ⟶ (row (op ⦋p⦌)).op ⋙ F)

/-- Extend the cone to every horizontal operator. -/
def rowDesc : (rowSystem R p).obj (op i) ⟶ F.obj (op i) :=
  Sigma.desc fun x : (SSet.stdSimplex.{0}.obj i.1.unop) _⦋p⦌ ↦
    g.app (op i.2) ≫ F.map (toRow i (SSet.stdSimplex.objEquiv x).op).op

@[reassoc]
theorem rowι_desc (a : i.1 ⟶ op ⦋p⦌) :
    rowι R i a ≫ rowDesc i g = g.app (op i.2) ≫ F.map (toRow i a).op :=
  Sigma.ι_comp_desc _ _

/-- A cone over the row defines a morphism of coefficient systems. -/
def rowLift : rowSystem R p ⟶ F where
  app j := rowDesc j.unop g
  naturality {j k} f := by
    apply rowSystem_ext R j.unop
    intro a
    have h : g.app (op j.unop.2) ≫ F.map ((row (op ⦋p⦌)).map f.unop.2).op =
        g.app (op k.unop.2) :=
      (g.naturality f.unop.2.op).symm.trans (Category.id_comp _)
    rw [rowι_desc_assoc, ← F.map_comp,
      show (toRow j.unop a).op ≫ f = (f.unop ≫ toRow j.unop a).op from rfl,
      comp_toRow, op_comp, F.map_comp, ← Category.assoc (g.app _), h]
    exact (rowι_map_assoc R j.unop a f.unop _).trans (rowι_desc _ _ _)

/-- The Yoneda equivalence in the first variable, retaining all vertical structure. -/
def rowHomEquiv (R : Ab.{u + 1}) (p : ℕ) (F : Indexᵒᵖ ⥤ Ab.{u + 1}) :
    (rowSystem R p ⟶ F) ≃ ((Functor.const _).obj R ⟶ (row (op ⦋p⦌)).op ⋙ F) where
  toFun := rowEvaluation
  invFun := rowLift
  left_inv f := by
    apply NatTrans.ext
    funext j
    apply rowSystem_ext R j.unop
    intro a
    change _ ≫ rowDesc _ _ = _
    rw [rowι_desc]
    change (_ ≫ f.app _) ≫ F.map _ = _
    erw [Category.assoc, ← f.naturality, ← Category.assoc, rowι_map, Category.comp_id]
  right_inv g := by
    apply NatTrans.ext
    funext j
    change rowι R (op ⦋p⦌, j.unop) (𝟙 _) ≫ rowDesc _ g = _
    rw [rowι_desc]
    change g.app j ≫ F.map (𝟙 _) = _
    erw [F.map_id, Category.comp_id]

end EtaleHomotopy.Bisimplicial
