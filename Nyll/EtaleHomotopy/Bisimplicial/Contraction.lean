/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Bisimplicial.Operators

/-!
# Exactness of the two diagrams of operators

Restricting a representable along the diagonal gives two independently
chosen simplex operators. Restricting it to a row fixes the target
of the first operator, leaving only the second simplex variable.
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Bisimplicial

open SimplicialObject.Augmented

variable (j : Index)

/-- Operators into the diagonal are pairs of simplices. -/
def diagonalOperatorsIso :
    operators (Functor.diag _) j ≅
      (augmentedProduct (SSet.Augmented.stdSimplex.obj j.1.unop)
        (SSet.Augmented.stdSimplex.obj j.2.unop)).left :=
  NatIso.ofComponents (fun _ ↦
    Equiv.toIso
      { toFun := fun f ↦ (SSet.stdSimplex.objEquiv.symm f.1.unop,
          SSet.stdSimplex.objEquiv.symm f.2.unop)
        invFun := fun x ↦ ((SSet.stdSimplex.objEquiv x.1).op,
          (SSet.stdSimplex.objEquiv x.2).op)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)

/-- The simplicial diagram of indices obtained by fixing the first index. -/
abbrev row (s : SimplexCategoryᵒᵖ) : SimplicialObject Index :=
  CategoryTheory.Prod.sectR s SimplexCategoryᵒᵖ

/-- A row of operators is a disjoint union of standard simplices. -/
def rowOperatorsIso (s : SimplexCategoryᵒᵖ) :
    operators (row s) j ≅
      (augmentedProduct (SimplicialObject.Augmented.const.obj (j.1 ⟶ s))
        (SSet.Augmented.stdSimplex.obj j.2.unop)).left :=
  NatIso.ofComponents (fun _ ↦
    Equiv.toIso
      { toFun := fun f ↦ (f.1, SSet.stdSimplex.objEquiv.symm f.2.unop)
        invFun := fun x ↦ (x.1, (SSet.stdSimplex.objEquiv x.2).op)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }) (by
          intro n m a
          apply ConcreteCategory.hom_ext
          intro x
          exact Prod.ext (Category.comp_id x.1) rfl)

variable (R : Ab.{u + 1}) (n : ℕ)

/-- The operator complex of the diagonal is exact in positive degrees. -/
theorem diagonalOperators_exactAt :
    ((operators (Functor.diag _) j).chainComplex R).ExactAt (n + 1) :=
  exactAt_product R n (diagonalOperatorsIso j)
    (SSet.Augmented.StandardSimplex.extraDegeneracy j.1.unop)
    (SSet.Augmented.StandardSimplex.extraDegeneracy j.2.unop)

/-- The operator complex of a row is exact in positive degrees. -/
theorem rowOperators_exactAt (s : SimplexCategoryᵒᵖ) :
    ((operators (row s) j).chainComplex R).ExactAt (n + 1) :=
  exactAt_product R n (rowOperatorsIso j s)
    (ExtraDegeneracy.const _) (SSet.Augmented.StandardSimplex.extraDegeneracy j.2.unop)

end EtaleHomotopy.Bisimplicial
