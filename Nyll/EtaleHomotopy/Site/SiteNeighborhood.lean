/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.SiteMap

/-!
# Étale neighborhoods for base change of the diagram site

A map out of an open into a base change gives a neighborhood of its
underlying map to the original level. Pulling along the given index
map makes the construction functorial.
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

/-- The étale neighborhoods of the composite into the original scheme
at the chosen level. -/
abbrev Neighborhood :=
  StructuredArrow (Over.mk (U.hom ≫ f.app U.level)) (Scheme.Etale.forget (X.obj U.level))

/-- Neighborhoods are cofiltered since the forgetful functor preserves finite limits. -/
instance : IsCofiltered (Neighborhood f U) := by
  have : RepresentablyFlat (Scheme.Etale.forget (X.obj U.level)) :=
    flat_of_preservesFiniteLimits _
  exact RepresentablyFlat.cofiltered _

variable {f U} {V W Z : StructuredArrow U (siteMap f)}

/-- The scheme morphism to the original étale open. -/
abbrev point (V : StructuredArrow U (siteMap f)) : U.left ⟶ V.right.left :=
  V.hom.left ≫ fst f V.right

@[reassoc]
theorem point_hom (V : StructuredArrow U (siteMap f)) :
    point V ≫ V.right.hom = (U.hom ≫ f.app U.level) ≫ X.map V.hom.base := by
  have h : V.hom.left ≫ (obj f V.right).hom = U.hom ≫ Y.map V.hom.base := V.hom.w
  erw [point, Category.assoc, fst_hom, ← Category.assoc, h, Category.assoc,
    f.naturality, Category.assoc]
  rfl

theorem base_comp (g : V ⟶ W) : V.hom.base ≫ g.right.base = W.hom.base :=
  congrArg (fun a ↦ a.base) (StructuredArrow.w g)

@[reassoc]
theorem point_comp (g : V ⟶ W) : point V ≫ g.right.left = point W := by
  have h : V.hom.left ≫ (map f g.right).left = W.hom.left :=
    congrArg (fun a ↦ a.left) (StructuredArrow.w g)
  erw [point, point, Category.assoc, ← map_fst, ← Category.assoc, h]
  rfl

/-- The neighborhood obtained by changing to the source level. -/
abbrev neighborhood (V : StructuredArrow U (siteMap f)) : Neighborhood f U :=
  StructuredArrow.mk (Y := (pullbackEtale (X.map V.hom.base)).obj V.right.obj)
    (Over.homMk (pullback.lift (point V) (U.hom ≫ f.app U.level) (point_hom V))
      (pullback.lift_snd _ _ _))

/-- Projection from the neighborhood to the original étale open. -/
abbrev proj (V : StructuredArrow U (siteMap f)) :
    (neighborhood V).right.left ⟶ V.right.left :=
  pullback.fst V.right.hom (X.map V.hom.base)

@[reassoc]
theorem proj_hom (V : StructuredArrow U (siteMap f)) :
    proj V ≫ V.right.hom = (neighborhood V).right.hom ≫ X.map V.hom.base :=
  pullback.condition

@[reassoc]
theorem neighborhood_proj (V : StructuredArrow U (siteMap f)) :
    (neighborhood V).hom.left ≫ proj V = point V :=
  pullback.lift_fst _ _ _

theorem neighborhood_ext {S : Scheme.{u}} {g h : S ⟶ (neighborhood V).right.left}
    (h₁ : g ≫ proj V = h ≫ proj V)
    (h₂ : g ≫ (neighborhood V).right.hom = h ≫ (neighborhood V).right.hom) : g = h :=
  pullback.hom_ext h₁ h₂

/-- Map of underlying schemes between the neighborhoods. -/
def neighborMap (g : V ⟶ W) :
    (neighborhood V).right.left ⟶ (neighborhood W).right.left :=
  pullback.lift (proj V ≫ g.right.left) (neighborhood V).right.hom
    (by
      erw [Category.assoc, g.right.w, proj_hom_assoc, Category.assoc, ← X.map_comp, base_comp]
      rfl)

@[reassoc]
theorem neighborMap_proj (g : V ⟶ W) :
    neighborMap g ≫ proj W = proj V ≫ g.right.left := pullback.lift_fst _ _ _

@[reassoc]
theorem neighborMap_hom (g : V ⟶ W) :
    neighborMap g ≫ (neighborhood W).right.hom = (neighborhood V).right.hom :=
  pullback.lift_snd _ _ _

theorem neighborhood_neighborMap (g : V ⟶ W) :
    (neighborhood V).hom.left ≫ neighborMap g = (neighborhood W).hom.left := by
  apply neighborhood_ext
  · erw [Category.assoc, neighborMap_proj, neighborhood_proj_assoc, point_comp, neighborhood_proj]
  · erw [Category.assoc, neighborMap_hom]
    exact (Over.w (neighborhood V).hom).trans (Over.w (neighborhood W).hom).symm

end SiteMap

end

end EtaleHomotopy
