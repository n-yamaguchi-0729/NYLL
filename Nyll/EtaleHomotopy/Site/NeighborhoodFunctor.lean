/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.SiteNeighborhood

/-!
# The comparison with ordinary étale neighborhoods

For a map out of an étale open into the image of a diagram site
functor, pass to an ordinary étale neighborhood over the source level.
Commuting comparison maps will produce cones over any finite diagram.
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

variable {f U} {V W Z : StructuredArrow U (siteMap f)}

/-- The induced arrow in the category of étale neighborhoods. -/
abbrev mapNeighborhood (g : V ⟶ W) : neighborhood V ⟶ neighborhood W :=
  StructuredArrow.homMk
    (MorphismProperty.Over.homMk (P := @Etale) (Q := ⊤) (A := (neighborhood V).right)
      (B := (neighborhood W).right) (neighborMap g) (neighborMap_hom g))
    (by
      apply Over.OverMorphism.ext
      exact neighborhood_neighborMap g)

/-- Two morphisms into a pulled back neighborhood agree if their projections agree. -/
theorem mapNeighborhood_ext {J : Neighborhood f U} (g h : J ⟶ neighborhood W)
    (he : g.right.left ≫ proj W = h.right.left ≫ proj W) : g = h := by
  apply StructuredArrow.hom_ext
  apply MorphismProperty.Over.Hom.ext (P := @Etale) (Q := ⊤)
  exact neighborhood_ext he ((MorphismProperty.Over.w g.right).trans
    (MorphismProperty.Over.w h.right).symm)

/-- Functor from arrows to étale neighborhoods. -/
abbrev toNeighborhood (f : Y ⟶ X) (U : EtaleOpen Y) :
    StructuredArrow U (siteMap f) ⥤ Neighborhood f U where
  obj := neighborhood
  map := mapNeighborhood
  map_id V := by
    apply mapNeighborhood_ext
    change neighborMap (𝟙 V) ≫ proj V = 𝟙 _ ≫ proj V
    rw [neighborMap_proj, Category.id_comp]
    exact Category.comp_id _
  map_comp {V W Z} g h := by
    apply mapNeighborhood_ext
    change neighborMap (g ≫ h) ≫ proj Z = (neighborMap g ≫ neighborMap h) ≫ proj Z
    rw [neighborMap_proj, Category.assoc, neighborMap_proj, ← Category.assoc, neighborMap_proj]
    exact (Category.assoc _ _ _).symm

end SiteMap

end

end EtaleHomotopy
