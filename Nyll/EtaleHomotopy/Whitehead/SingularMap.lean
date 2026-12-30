/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.HomotopyCategory
public import Nyll.EtaleHomotopy.Pro.Completion.Derived

/-!
# Singular complexes of based maps of realizations

Use the adjunction unit to mark the singular complex. A continuous
map preserving the given marks then induces a pointed simplicial map,
and a relative homotopy induces a pointed cylinder homotopy.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Functor.LaxMonoidal
open scoped SSet Simplicial unitInterval

universe u

namespace EtaleHomotopy.Coskeleton

variable {X Y Z : PointedSSet.{u}} {f g : |X.right| ⟶ |Y.right|} {k : |Y.right| ⟶ |Z.right|}

/-- The mark on a singular realization factors through the singular complex
of the realization of the distinguished vertex. -/
theorem singular_mark (X : PointedSSet.{u}) :
    (singularRealization.obj X).hom =
      sSetTopAdj.unit.app Δ[0] ≫ TopCat.toSSet.map (SSet.toTop.map X.hom) :=
  sSetTopAdj.unit.naturality X.hom

/-- Apply the singular complex to a continuous map preserving the base point. -/
def singularMap (f : |X.right| ⟶ |Y.right|) (h : SSet.toTop.map X.hom ≫ f =
    SSet.toTop.map Y.hom) : singularRealization.obj X ⟶ singularRealization.obj Y :=
  Under.homMk (TopCat.toSSet.map f) (by
    erw [singular_mark X, singular_mark Y, Category.assoc, ← Functor.map_comp, h]
    rfl)

theorem singularMap_id (X : PointedSSet.{u}) :
    singularMap (X := X) (Y := X) (𝟙 _) (Category.comp_id _) = 𝟙 _ :=
  Under.UnderMorphism.ext (TopCat.toSSet.map_id _)

variable (hf : SSet.toTop.map X.hom ≫ f = SSet.toTop.map Y.hom)
  (hg : SSet.toTop.map X.hom ≫ g = SSet.toTop.map Y.hom)
  (hk : SSet.toTop.map Y.hom ≫ k = SSet.toTop.map Z.hom)

theorem singularMap_comp :
    singularMap (X := X) (Y := Y) f hf ≫ singularMap (X := Y) (Y := Z) k hk =
      singularMap (X := X) (Y := Z) (f ≫ k) (by rw [← Category.assoc, hf, hk]) :=
  Under.UnderMorphism.ext (TopCat.toSSet.map_comp f k).symm

/-- A homotopy of continuous maps fixed at the base point yields a
pointed homotopy of the singular maps. -/
def singularMapHomotopy (H : TopCat.Homotopy f g)
    (h : ∀ (t : I) a, H (t, SSet.toTop.map X.hom a) = SSet.toTop.map Y.hom a) :
    PointedSSet.Homotopy (singularMap (X := X) (Y := Y) f hf)
      (singularMap (X := X) (Y := Y) g hg) where
  hom := H.toSSet
  marked := by
    have e : SSet.toTop.map X.hom ▷ TopCat.I ≫ H.h =
        fst _ _ ≫ SSet.toTop.map Y.hom :=
      ConcreteCategory.hom_ext _ _ fun p ↦ h (TopCat.I.homeomorph p.2) p.1
    erw [singular_mark X, singular_mark Y, comp_whiskerRight, Category.assoc]
    dsimp only [TopCat.Homotopy.toSSet]
    erw [← whisker_exchange_assoc, μ_natural_left_assoc, ← Functor.map_comp, e,
      Functor.map_comp, Functor.Monoidal.μ_fst_assoc, whiskerLeft_fst_assoc,
      whiskerRight_fst_assoc]

end EtaleHomotopy.Coskeleton
