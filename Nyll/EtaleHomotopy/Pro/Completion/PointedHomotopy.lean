/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Completion.PathObject
public import Nyll.EtaleHomotopy.Pro.Completion.Pointed

/-!
# Pointed homotopies in the localization

The path object is pointed by the constant path at the marked vertex.
Both endpoint evaluations preserve points. Their images agree in the
localization because they have a common section, and evaluation at
zero is a weak equivalence.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace SimplicialPath

variable (Y : PointedSSet.{u})

/-- Point the path space by the constant path at the marked vertex. -/
def pointed : PointedSSet.{u} := Under.mk (Y.hom ≫ constant Y.right)

/-- Insert the constant paths. -/
def sectionMap : Y ⟶ pointed Y := Under.homMk (constant Y.right) rfl

/-- Evaluation at zero as a pointed map. -/
def atZero : pointed Y ⟶ Y :=
  Under.homMk (start Y.right) (by
    change (Y.hom ≫ constant Y.right) ≫ start Y.right = _
    rw [Category.assoc, constant_start, Category.comp_id])

/-- Evaluation at one as a pointed map. -/
def atOne : pointed Y ⟶ Y :=
  Under.homMk (finish Y.right) (by
    change (Y.hom ≫ constant Y.right) ≫ finish Y.right = _
    rw [Category.assoc, constant_finish, Category.comp_id])

/-- The endpoints agree in the pointed homotopy category. -/
theorem map_atZero_eq_atOne :
    pointedHomotopyType.map (atZero Y) = pointedHomotopyType.map (atOne Y) := by
  have e₀ : sectionMap Y ≫ atZero Y = 𝟙 Y := Under.UnderMorphism.ext (constant_start Y.right)
  have e₁ : sectionMap Y ≫ atOne Y = 𝟙 Y := Under.UnderMorphism.ext (constant_finish Y.right)
  have : IsIso (pointedHomotopyType.map (atZero Y)) :=
    isIso_pointedHomotopyType_map (weakEquivalence_start Y.right)
  have hs : pointedHomotopyType.map (sectionMap Y) = inv (pointedHomotopyType.map (atZero Y)) := by
    rw [← cancel_mono (pointedHomotopyType.map (atZero Y)), IsIso.inv_hom_id,
      ← Functor.map_comp, e₀, pointedHomotopyType.map_id]
  rw [← cancel_epi (inv (pointedHomotopyType.map (atZero Y))), ← hs,
    ← Functor.map_comp, ← Functor.map_comp, e₀, e₁]

end SimplicialPath

open SimplicialPath

/-- Homotopies constant on the marked vertex identify maps after pointed localization. -/
theorem pointedHomotopyType_map_eq_of_homotopy {X Y : PointedSSet.{u}} {f g : X ⟶ Y}
    (H : SSet.Homotopy f.right g.right)
    (h : X.hom ▷ Δ[1] ≫ H.h = fst Δ[0] Δ[1] ≫ Y.hom) :
    pointedHomotopyType.map f = pointedHomotopyType.map g := by
  let p : X ⟶ pointed Y := Under.homMk (transpose H.h) (by
    change X.hom ≫ transpose H.h = Y.hom ≫ constant Y.right
    rw [← transpose_precomp, h, constant, ← transpose_precomp]
    rfl)
  have hp : p ≫ atZero Y = f :=
    Under.UnderMorphism.ext ((transpose_start H.h).trans H.h₀)
  have hq : p ≫ atOne Y = g :=
    Under.UnderMorphism.ext ((transpose_finish H.h).trans H.h₁)
  rw [← hp, ← hq, Functor.map_comp, Functor.map_comp, map_atZero_eq_atOne]

end EtaleHomotopy
