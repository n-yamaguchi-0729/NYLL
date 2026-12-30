/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Family

/-!
# Contraction of the simplicial cylinder

Taking the minimum in the two interval coordinates provides a
simplicial deformation from the lower-face projection to the identity.
-/

@[expose] public section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable (X : SSet.{u})

/-- Keep the base fixed and take the minimum of the two interval coordinates. -/
noncomputable def cylinderMinimum : (X ⊗ Δ[1]) ⊗ Δ[1] ⟶ X ⊗ Δ[1] where
  app _ := TypeCat.ofHom fun x ↦
    (x.1.1, SSet.stdSimplex.objMk
      ⟨fun i ↦ min (SSet.stdSimplex.asOrderHom x.1.2 i) (SSet.stdSimplex.asOrderHom x.2 i),
        fun _ _ h ↦ min_le_min ((SSet.stdSimplex.asOrderHom x.1.2).monotone h)
          ((SSet.stdSimplex.asOrderHom x.2).monotone h)⟩)
  naturality _ _ _ := rfl

/-- The bottom face is a simplicial deformation retract of the cylinder. -/
noncomputable def cylinderContraction :
    SSet.Homotopy (fst X Δ[1] ≫ SSet.ι₀) (𝟙 (X ⊗ Δ[1])) where
  h := cylinderMinimum X
  h₀ := by
    refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    apply Prod.ext
    · rfl
    · refine SSet.stdSimplex.ext _ _ fun i ↦ ?_
      exact min_eq_right (Fin.zero_le _)
  h₁ := by
    refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    apply Prod.ext
    · rfl
    · refine SSet.stdSimplex.ext _ _ fun i ↦ ?_
      have h : ∀ a : Fin 2, a ≤ 1 := by decide
      exact min_eq_left (h _)
  rel := by
    refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    exact False.elim x.1.property

end EtaleHomotopy
