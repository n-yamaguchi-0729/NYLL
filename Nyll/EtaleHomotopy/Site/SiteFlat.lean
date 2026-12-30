/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.NeighborhoodCone

/-!
# Representable flatness for the étale site of a diagram

A finite family of structured arrows first yields a finite diagram
of ordinary étale neighborhoods. Any cone over this diagram yields
a cone over the original one.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {ι : Type} [SmallCategory ι]

open CategoryTheory.Limits

noncomputable section

namespace SiteMap

variable {X Y : ι ⥤ Scheme.{u}} (f : Y ⟶ X) (U : EtaleOpen Y)

/-- Lift a cone in the ordinary neighborhood category to a cone in
the category of arrows to the site functor. -/
def liftCone {J : Type*} [Category* J] (D : J ⥤ StructuredArrow U (siteMap f))
    (c : Cone (D ⋙ toNeighborhood f U)) : Cone D where
  pt := ofNeighborhood c.pt
  π :=
    { app := fun j ↦ lift (V := D.obj j) (c.π.app j)
      naturality := by
        intro i j g
        refine (Category.id_comp _).trans ?_
        have h : c.π.app i ≫ mapNeighborhood (D.map g) = c.π.app j := c.w g
        exact ((lift_comp (c.π.app i) (D.map g)).trans
          (congrArg (fun a ↦ lift (V := D.obj j) a) h)).symm }

/-- The indexing category for evaluation of the inverse image is cofiltered. -/
theorem cofiltered : IsCofiltered (StructuredArrow U (siteMap f)) := by
  refine IsCofiltered.of_cone_nonempty.{0} _ (fun {J} _ _ D ↦ ?_)
  obtain ⟨c⟩ := IsCofiltered.cone_nonempty (D ⋙ toNeighborhood f U)
  exact ⟨liftCone f U D c⟩

end SiteMap

instance {X Y : ι ⥤ Scheme.{u}} (f : Y ⟶ X) : RepresentablyFlat (siteMap f) where
  cofiltered := SiteMap.cofiltered f

end

end EtaleHomotopy
