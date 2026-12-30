/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.NeighborhoodFunctor

/-!
# A cone from ordinary neighborhoods

A cone over the ordinary neighborhood diagram determines a cone
over the original structured arrows. This is the essential step in
proving flatness of the functor of étale sites.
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

variable {f U} {V W : StructuredArrow U (siteMap f)} {A : Neighborhood f U}

/-- An étale neighborhood determines a map into a pulled back open in the same level. -/
abbrev ofNeighborhood (A : Neighborhood f U) : StructuredArrow U (siteMap f) :=
  StructuredArrow.mk (Y := (levelInclusion X U.level).obj A.right)
    ⟨𝟙 _, pullback.lift A.hom.left U.hom (Over.w A.hom), by
      erw [pullback.lift_snd, Y.map_id, Category.comp_id]⟩

@[reassoc]
theorem ofNeighborhood_point (A : Neighborhood f U) :
    point (ofNeighborhood A) = A.hom.left :=
  pullback.lift_fst _ _ _

/-- The map of étale opens corresponding to a morphism of neighborhoods. -/
abbrev liftOpen (g : A ⟶ neighborhood V) : (ofNeighborhood A).right ⟶ V.right :=
  ⟨V.hom.base, g.right.left ≫ proj V,
    (Category.assoc _ _ _).trans
      ((congrArg (g.right.left ≫ ·) (proj_hom V)).trans
        ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ X.map V.hom.base) (MorphismProperty.Over.w g.right))))⟩

theorem liftOpen_point (g : A ⟶ neighborhood V) :
    point (ofNeighborhood A) ≫ (liftOpen g).left = point V := by
  have he : A.hom.left ≫ g.right.left = (neighborhood V).hom.left :=
    congrArg (fun a ↦ a.left) (StructuredArrow.w g)
  change point (ofNeighborhood A) ≫ g.right.left ≫ proj V = _
  erw [ofNeighborhood_point, ← Category.assoc, he, neighborhood_proj]

theorem liftOpen_comm (g : A ⟶ neighborhood V) :
    (ofNeighborhood A).hom ≫ (siteMap f).map (liftOpen g) = V.hom := by
  have hb : ((ofNeighborhood A).hom ≫ (siteMap f).map (liftOpen g)).base = V.hom.base :=
    Category.id_comp _
  apply EtaleOpen.hom_ext hb
  apply hom_ext f
  · change ((ofNeighborhood A).hom.left ≫ (map f (liftOpen g)).left) ≫ fst f V.right = point V
    exact (Category.assoc _ _ _).trans
      ((congrArg ((ofNeighborhood A).hom.left ≫ ·) (map_fst f (liftOpen g))).trans
        ((Category.assoc _ _ _).symm.trans (liftOpen_point g)))
  · exact (EtaleOpen.Hom.w _).trans
      ((congrArg (fun b ↦ U.hom ≫ Y.map b) hb).trans V.hom.w.symm)

/-- The desired morphism to a structured arrow from any ordinary neighborhood cone. -/
abbrev lift (g : A ⟶ neighborhood V) : ofNeighborhood A ⟶ V :=
  StructuredArrow.homMk (liftOpen g) (liftOpen_comm g)

/-- Naturality of the lift with respect to maps of the diagram. -/
theorem lift_comp (g : A ⟶ neighborhood V) (h : V ⟶ W) :
    lift g ≫ h = lift (g ≫ mapNeighborhood h) := by
  apply StructuredArrow.hom_ext
  apply EtaleOpen.hom_ext
  · exact base_comp h
  · exact (Category.assoc _ _ _).trans
      ((congrArg (g.right.left ≫ ·) (neighborMap_proj h).symm).trans
        (Category.assoc _ _ _).symm)

end SiteMap

end

end EtaleHomotopy
