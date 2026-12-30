/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Completion.PointedHomotopy

/-!
# Pointed simplicial homotopies

Package a simplicial homotopy with constancy on the whole cylinder
over the distinguished vertex. The resulting homotopies can be
composed on either side by pointed simplicial maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedSSet

variable {X Y Z : PointedSSet.{u}}

/-- A homotopy of simplicial maps relative to the distinguished vertex. -/
structure Homotopy (f g : X ⟶ Y) where
  /-- The underlying homotopy. -/
  hom : SSet.Homotopy f.right g.right
  /-- The marked point does not move. -/
  marked : X.hom ▷ Δ[1] ≫ hom.h = fst Δ[0] Δ[1] ≫ Y.hom

namespace Homotopy

variable {f g : X ⟶ Y} (H : Homotopy f g)

include H in
/-- A pointed homotopy is identified by pointed localization. -/
theorem map_eq : pointedHomotopyType.map f = pointedHomotopyType.map g :=
  pointedHomotopyType_map_eq_of_homotopy H.hom H.marked

/-- Precompose by a pointed map. -/
def precomp (i : Z ⟶ X) : Homotopy (i ≫ f) (i ≫ g) where
  hom :=
    { h := i.right ▷ Δ[1] ≫ H.hom.h
      h₀ := by rw [SSet.ι₀_comp_assoc, H.hom.h₀]; rfl
      h₁ := by rw [SSet.ι₁_comp_assoc, H.hom.h₁]; rfl
      rel := by
        refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
        exact False.elim x.1.property }
  marked := by
    change Z.hom ▷ Δ[1] ≫ i.right ▷ Δ[1] ≫ H.hom.h = _
    rw [← Category.assoc, ← comp_whiskerRight, Under.w, H.marked]

/-- Postcompose by a pointed map. -/
def postcomp (j : Y ⟶ Z) : Homotopy (f ≫ j) (g ≫ j) where
  hom :=
    { h := H.hom.h ≫ j.right
      h₀ := by rw [← Category.assoc, H.hom.h₀]; rfl
      h₁ := by rw [← Category.assoc, H.hom.h₁]; rfl
      rel := by
        refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
        exact False.elim x.1.property }
  marked := by
    change X.hom ▷ Δ[1] ≫ H.hom.h ≫ j.right = _
    rw [← Category.assoc, H.marked, Category.assoc, Under.w]

end Homotopy

end EtaleHomotopy.PointedSSet
