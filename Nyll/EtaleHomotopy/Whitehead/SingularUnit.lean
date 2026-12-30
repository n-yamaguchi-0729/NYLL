/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.Stage

/-!
# The singular unit on graph models

On a singular model the counit of realization is an inverse to the unit
up to pointed homotopy. Naturality gives the same property on the graph
model, where the second projection is invertible.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Simplicial

universe u w t

namespace EtaleHomotopy.Coskeleton

open PointedSSet

private theorem counit_mark (X : PointedSSet.{u}) :
    SSet.toTop.map (singularRealization.obj X).hom ≫ sSetTopAdj.counit.app |X.right| =
      SSet.toTop.map X.hom := by
  change SSet.toTop.map (X.hom ≫ sSetTopAdj.unit.app X.right) ≫
    sSetTopAdj.counit.app |X.right| = _
  rw [SSet.toTop.map_comp, Category.assoc, sSetTopAdj.left_triangle_components,
    Category.comp_id]

theorem isIso_unit_on_singular (X : PointedSSet.{u}) :
    IsIso (quotient.map (singularUnit.app (singularRealization.obj X))) := by
  let f := singularMap (X := singularRealization.obj X) (Y := X)
    (sSetTopAdj.counit.app |X.right|) (counit_mark X)
  have h : singularUnit.app (singularRealization.obj X) ≫ f =
      𝟙 (singularRealization.obj X) :=
    Under.UnderMorphism.ext (sSetTopAdj.right_triangle_components |X.right|)
  have : IsIso (quotient.map f) :=
    isIso_quotient_singularMap (X := singularRealization.obj X) (Y := X) _
      (homotopyEquivalence_realizationCounit X.right) (counit_mark X)
  exact IsIso.of_isIso_fac_right (show quotient.map (singularUnit.app
    (singularRealization.obj X)) ≫ quotient.map f = 𝟙 _ by
      rw [← quotient.map_comp, h]
      exact quotient.map_id _)

theorem isIso_unit_of_projection {A B : PointedSSet.{u}} (p : A ⟶ B)
    [IsIso (quotient.map p)] [IsIso (quotient.map (singularUnit.app B))] :
    IsIso (quotient.map (singularUnit.app A)) := by
  have hp : IsIso (pointedHomotopyType.map p) :=
    inferInstanceAs (IsIso (toLocalization.map (quotient.map p)))
  have : IsIso (quotient.map (singularRealization.map p)) :=
    (NatIso.isIso_map_iff singularQuotientIso p).mp
      (inferInstanceAs (IsIso (singularQuotient.map (pointedHomotopyType.map p))))
  exact IsIso.of_isIso_fac_right (show quotient.map (singularUnit.app A) ≫
    quotient.map (singularRealization.map p) = quotient.map p ≫
      quotient.map (singularUnit.app B) by
        rw [← quotient.map_comp, ← quotient.map_comp]
        exact congrArg quotient.map (singularUnit.naturality p).symm)

end EtaleHomotopy.Coskeleton

namespace EtaleHomotopy.Whitehead.Stage

open PointedSSet Coskeleton

variable {P Q : Pro.{w, t} ConnectedHoPointedSSet.{u}} {f : P ⟶ Q} (r : Stage f)

theorem source_unit : IsIso (quotient.map (singularUnit.app r.X)) :=
  isIso_unit_on_singular _

theorem target_unit : IsIso (quotient.map (singularUnit.app r.B)) := by
  have : IsIso (quotient.map (singularUnit.app r.Y)) := isIso_unit_on_singular _
  exact isIso_unit_of_projection (Graph.projection r.X r.Y)

end EtaleHomotopy.Whitehead.Stage
