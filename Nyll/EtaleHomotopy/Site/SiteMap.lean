/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.OrdinaryBaseChange

/-!
# The morphism of étale sites attached to a map of diagrams

Levelwise pullback defines a continuous functor, including on
nonvertical morphisms. Its direct image restricts on each level
to the usual direct image.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {ι : Type} [SmallCategory ι]

open CategoryTheory.Limits

noncomputable section

variable {X Y : ι ⥤ Scheme.{u}} (f : Y ⟶ X)

namespace SiteMap

/-- Pullback of an étale open at its own level. -/
abbrev obj (U : EtaleOpen X) : EtaleOpen Y :=
  ⟨U.level, (pullbackEtale (f.app U.level)).obj U.obj⟩

/-- The map of underlying schemes from a pulled back open. -/
abbrev fst (U : EtaleOpen X) : (obj f U).left ⟶ U.left :=
  pullback.fst U.hom (f.app U.level)

@[reassoc]
theorem fst_hom (U : EtaleOpen X) : fst f U ≫ U.hom = (obj f U).hom ≫ f.app U.level :=
  pullback.condition

/-- A map into a pulled back étale open is determined by both projections. -/
theorem hom_ext {U : EtaleOpen X} {Z : Scheme.{u}} {g h : Z ⟶ (obj f U).left}
    (h₁ : g ≫ fst f U = h ≫ fst f U) (h₂ : g ≫ (obj f U).hom = h ≫ (obj f U).hom) :
    g = h :=
  pullback.hom_ext h₁ h₂

variable {U V W : EtaleOpen X}

/-- Pullback on morphisms respects the specified index map. -/
def map (g : U ⟶ V) : obj f U ⟶ obj f V where
  base := g.base
  left := pullback.lift (fst f U ≫ g.left) ((obj f U).hom ≫ Y.map g.base)
    (by rw [Category.assoc, g.w, fst_hom_assoc, Category.assoc, f.naturality])
  w := pullback.lift_snd _ _ _

@[reassoc]
theorem map_fst (g : U ⟶ V) : (map f g).left ≫ fst f V = fst f U ≫ g.left :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem map_snd (g : U ⟶ V) :
    (map f g).left ≫ (obj f V).hom = (obj f U).hom ≫ Y.map g.base := (map f g).w

theorem map_id (U : EtaleOpen X) : map f (𝟙 U) = 𝟙 _ := by
  refine EtaleOpen.hom_ext rfl ?_
  apply hom_ext
  · rw [map_fst, EtaleOpen.id_left, EtaleOpen.id_left, Category.id_comp, Category.comp_id]
  · rw [map_snd, EtaleOpen.id_left, EtaleOpen.id_base, Y.map_id, Category.id_comp, Category.comp_id]

theorem map_comp (g : U ⟶ V) (h : V ⟶ W) :
    map f (g ≫ h) = map f g ≫ map f h := by
  refine EtaleOpen.hom_ext rfl ?_
  apply hom_ext
  · rw [map_fst, EtaleOpen.comp_left, EtaleOpen.comp_left, Category.assoc, map_fst,
      map_fst_assoc]
  · rw [map_snd, EtaleOpen.comp_left, Category.assoc, map_snd, map_snd_assoc,
      EtaleOpen.comp_base, Y.map_comp]

end SiteMap

/-- Base change on the étale sites of diagrams. -/
def siteMap : EtaleOpen X ⥤ EtaleOpen Y where
  obj := SiteMap.obj f
  map := SiteMap.map f
  map_id := SiteMap.map_id f
  map_comp := SiteMap.map_comp f

/-- Pullback on étale opens commutes with inclusion of a level. -/
def siteMapLevel (n : ι) :
    levelInclusion X n ⋙ siteMap f ≅ pullbackEtale (f.app n) ⋙ levelInclusion Y n :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro U V g
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine EtaleOpen.hom_ext rfl ?_
    change (SiteMap.map f ((levelInclusion X n).map g)).left = _
    apply SiteMap.hom_ext f
    · rw [SiteMap.map_fst]
      exact (pullback.lift_fst _ _ _).symm
    · rw [SiteMap.map_snd, levelInclusion_map_base, Y.map_id, Category.comp_id]
      exact (pullback.lift_snd _ _ _).symm)

end

end EtaleHomotopy
