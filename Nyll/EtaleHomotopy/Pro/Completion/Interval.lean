/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Contraction of a simplicial interval

Taking the pointwise minimum of two monotone maps into the interval
interpolates between the constant zero map and the identity. We record
the two restrictions needed for the pointed path object.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.SimplicialPath

/-- Truncate the running time of a path at the interval parameter. -/
def truncate (X : SSet.{u}) : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ X ⊗ Δ[1] where
  app _ := TypeCat.ofHom fun p ↦ (p.1.1, SSet.stdSimplex.objMk
    { toFun := fun i ↦ min (SSet.stdSimplex.asOrderHom p.1.2 i)
        (SSet.stdSimplex.asOrderHom p.2 i)
      monotone' := fun _ _ h ↦ min_le_min ((SSet.stdSimplex.asOrderHom _).monotone h)
        ((SSet.stdSimplex.asOrderHom _).monotone h) })
  naturality _ _ _ := rfl

/-- At parameter zero, the time is always zero. -/
theorem truncate_zero (X : SSet.{u}) :
    (SSet.ι₀ (X := X) ▷ Δ[1]) ≫ truncate X = fst X Δ[1] ≫ SSet.ι₀ := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  refine Prod.ext rfl (SSet.stdSimplex.ext (d := n.unop.len) _ _ fun i ↦ ?_)
  exact min_eq_left (Fin.zero_le _)

/-- At parameter one, the time is unchanged. -/
theorem truncate_one (X : SSet.{u}) :
    (SSet.ι₁ (X := X) ▷ Δ[1]) ≫ truncate X = 𝟙 _ := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  refine Prod.ext rfl (SSet.stdSimplex.ext (d := n.unop.len) _ _ fun i ↦ ?_)
  exact min_eq_right (Fin.le_last _)

end EtaleHomotopy.SimplicialPath
