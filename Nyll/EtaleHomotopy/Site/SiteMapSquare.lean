/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.NeighborhoodCone
public import Mathlib.CategoryTheory.GuitartExact.Opposite

/-!
# Exactness of the change of base square at one level

A map from a level open to a pulled back étale open factors through
the neighborhood on the source level. Every other such factorization
maps to this one. This proves Guitart exactness of the square needed
to commute right Kan extension with direct image.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {J : Type} [SmallCategory J] {X Y : J ⥤ Scheme.{u}} (f : Y ⟶ X)
  (n : J)

/-- The square for right Kan extension from a level of the diagram site. -/
abbrev siteMapSquare : TwoSquare (pullbackEtale (f.app n)) (levelInclusion X n)
    (levelInclusion Y n) (siteMap f) :=
  (siteMapLevel f n).inv

namespace SiteMap

variable {f n} {V : (Y.obj n).Etale} {U : EtaleOpen X}
  (g : (levelInclusion Y n).obj V ⟶ (siteMap f).obj U)

/-- The étale open over `Xₙ` obtained by pulling back along the operator of `g`. -/
abbrev factorOpen : (X.obj n).Etale :=
  (neighborhood (StructuredArrow.mk g)).right

/-- First arrow of the canonical factorization in the base change square. -/
abbrev factorIn : V ⟶ (pullbackEtale (f.app n)).obj (factorOpen g) :=
  MorphismProperty.Over.homMk (P := @Etale) (Q := ⊤)
    (A := V) (B := (pullbackEtale (f.app n)).obj (factorOpen g))
    (ofNeighborhood (neighborhood (StructuredArrow.mk g))).hom.left (pullback.lift_snd _ _ _)

/-- Second arrow of the canonical factorization. -/
abbrev factorOut : (levelInclusion X n).obj (factorOpen g) ⟶ U :=
  liftOpen (V := StructuredArrow.mk g) (𝟙 _)

/-- The two arrows compose to the given map. -/
theorem factor_comm :
    (levelInclusion Y n).map (factorIn g) ≫ (siteMapSquare f n).app (factorOpen g) ≫
        (siteMap f).map (factorOut g) = g := by
  change (ofNeighborhood (neighborhood (StructuredArrow.mk g))).hom ≫ 𝟙 _ ≫
    (siteMap f).map (factorOut g) = g
  rw [Category.id_comp]
  exact liftOpen_comm (V := StructuredArrow.mk g) (𝟙 _)

/-- The distinguished object of the category of factorizations. -/
abbrev factor : (siteMapSquare f n).StructuredArrowRightwards g :=
  TwoSquare.StructuredArrowRightwards.mk _ _ _ (factorIn g) (factorOut g) (factor_comm g)

variable {W : (X.obj n).Etale} (a : V ⟶ (pullbackEtale (f.app n)).obj W)
  (b : (levelInclusion X n).obj W ⟶ U)
  (h : (levelInclusion Y n).map a ≫ (siteMapSquare f n).app W ≫ (siteMap f).map b = g)

include h in
theorem factor_base : b.base = g.base := by
  change (levelInclusion Y n).map a ≫ 𝟙 _ ≫ (siteMap f).map b = g at h
  erw [Category.id_comp] at h
  exact (Category.id_comp b.base).symm.trans (congrArg EtaleOpen.Hom.base h)

/-- Map of étale opens from an arbitrary factorization to the distinguished one. -/
abbrev factorMap : W ⟶ factorOpen g :=
  MorphismProperty.Over.homMk (P := @Etale) (Q := ⊤) (A := W) (B := factorOpen g)
    (pullback.lift b.left W.hom (by
      change b.left ≫ U.hom = W.hom ≫ X.map g.base
      rw [← factor_base g a b h]
      exact b.w)) (pullback.lift_snd _ _ _)

theorem factorMap_out :
    (levelInclusion X n).map (factorMap g a b h) ≫ factorOut g = b := by
  refine EtaleOpen.hom_ext ((Category.id_comp _).trans (factor_base g a b h).symm) ?_
  change (factorMap g a b h).left ≫ 𝟙 _ ≫ proj (StructuredArrow.mk g) = _
  rw [Category.id_comp]
  exact pullback.lift_fst _ _ _

theorem factorMap_in :
    a ≫ (pullbackEtale (f.app n)).map (factorMap g a b h) = factorIn g := by
  apply MorphismProperty.Over.Hom.ext (P := @Etale) (Q := ⊤)
  apply pullback.hom_ext
  · change (a.left ≫ pullback.lift _ _ _) ≫ pullback.fst _ _ =
      point (ofNeighborhood (neighborhood (StructuredArrow.mk g)))
    erw [Category.assoc, pullback.lift_fst, ofNeighborhood_point]
    apply neighborhood_ext (V := StructuredArrow.mk g)
    · erw [Category.assoc, Category.assoc, neighborhood_proj]
      have he : (factorMap g a b h).left ≫ proj (StructuredArrow.mk g) = b.left :=
        pullback.lift_fst _ _ _
      erw [he]
      change (levelInclusion Y n).map a ≫ 𝟙 _ ≫ (siteMap f).map b = g at h
      erw [Category.id_comp] at h
      change _ = g.left ≫ fst f U
      rw [← h]
      exact (congrArg (a.left ≫ ·) (map_fst f b).symm).trans (Category.assoc _ _ _).symm
    · erw [Category.assoc, Category.assoc, MorphismProperty.Over.w, pullback.condition,
        ← Category.assoc]
      exact (congrArg (· ≫ f.app n) (MorphismProperty.Over.w a)).trans
        (Over.w (neighborhood (StructuredArrow.mk g)).hom).symm
  · let k : V ⟶ (pullbackEtale (f.app n)).obj (factorOpen g) :=
      a ≫ (pullbackEtale (f.app n)).map (factorMap g a b h)
    exact (MorphismProperty.Over.w k).trans (MorphismProperty.Over.w (factorIn g)).symm

/-- Every factorization maps to the distinguished one. -/
theorem nonempty_hom_factor (A : (siteMapSquare f n).StructuredArrowRightwards g) :
    Nonempty (A ⟶ factor g) := by
  obtain ⟨W, a, b, h, rfl⟩ := TwoSquare.StructuredArrowRightwards.mk_surjective A
  refine ⟨StructuredArrow.homMk (CostructuredArrow.homMk (factorMap g a b h)
    (factorMap_out g a b h)) ?_⟩
  apply CostructuredArrow.hom_ext
  exact factorMap_in g a b h

end SiteMap

instance : (siteMapSquare f n).GuitartExact where
  isConnected_rightwards {_ _} g := by
    have : Nonempty ((siteMapSquare f n).StructuredArrowRightwards g) := ⟨SiteMap.factor g⟩
    apply zigzag_isConnected
    intro A B
    obtain ⟨a⟩ := SiteMap.nonempty_hom_factor g A
    obtain ⟨b⟩ := SiteMap.nonempty_hom_factor g B
    exact Zigzag.of_hom_inv a b

end EtaleHomotopy
