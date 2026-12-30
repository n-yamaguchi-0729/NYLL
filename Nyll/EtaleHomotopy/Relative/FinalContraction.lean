/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.PathMap

/-!
# Contraction onto the final endpoint of a simplicial path

Replacing each time by the maximum of that time and the deformation
parameter gives a deformation to the constant final path. This
deformation preserves the terminal endpoint throughout.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.SimplicialPath

variable (X : SSet.{u})

/-- Advance the path time to at least the given deformation parameter. -/
def advance : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ X ⊗ Δ[1] where
  app _ := TypeCat.ofHom fun p ↦ (p.1.1, SSet.stdSimplex.objMk
    { toFun := fun i ↦ max (SSet.stdSimplex.asOrderHom p.1.2 i)
        (SSet.stdSimplex.asOrderHom p.2 i)
      monotone' := fun _ _ h ↦ max_le_max ((SSet.stdSimplex.asOrderHom _).monotone h)
        ((SSet.stdSimplex.asOrderHom _).monotone h) })
  naturality _ _ _ := rfl

theorem advance_zero : (SSet.ι₀ (X := X) ▷ Δ[1]) ≫ advance X = 𝟙 _ := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  refine Prod.ext rfl (SSet.stdSimplex.ext (d := n.unop.len) _ _ fun i ↦ ?_)
  exact max_eq_right (Fin.zero_le _)

theorem advance_one : (SSet.ι₁ (X := X) ▷ Δ[1]) ≫ advance X = fst X Δ[1] ≫ SSet.ι₁ := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  refine Prod.ext rfl (SSet.stdSimplex.ext (d := n.unop.len) _ _ fun i ↦ ?_)
  exact max_eq_left (Fin.le_last _)

theorem one_advance : SSet.ι₁ ≫ advance X = fst X Δ[1] ≫ SSet.ι₁ := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  refine Prod.ext rfl (SSet.stdSimplex.ext (d := n.unop.len) _ _ fun i ↦ ?_)
  exact max_eq_right (Fin.le_last _)

/-- The homotopy to the constant final path. -/
def contractFinal : SSet.Homotopy (𝟙 (paths X)) (finish X ≫ constant X) where
  h := transpose (advance (paths X) ≫ eval X)
  h₀ := by
    rw [← transpose_precomp, ← Category.assoc, advance_zero, Category.id_comp, eval,
      Equiv.apply_symm_apply]
    rfl
  h₁ := by
    rw [← transpose_precomp, ← Category.assoc, advance_one, Category.assoc,
      constant, ← transpose_precomp]
    rfl
  rel := by
    refine SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact False.elim x.1.property

/-- The homotopy is over the prescribed final endpoint. -/
theorem contractFinal_finish :
    (contractFinal X).h ≫ finish X = fst _ _ ≫ finish X := by
  change transpose (advance (paths X) ≫ eval X) ≫ finish X = _
  rw [transpose_finish, ← Category.assoc, one_advance, Category.assoc]
  rfl

end EtaleHomotopy.SimplicialPath
