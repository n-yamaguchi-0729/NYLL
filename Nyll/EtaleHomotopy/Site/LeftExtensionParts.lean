/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.RestrictionAdjunctions
public import Nyll.EtaleHomotopy.Site.ComponentColimits
public import Mathlib.CategoryTheory.Functor.Flat

/-!
# Indexing categories for extension from a level

At an étale open `U`, the index category of the left Kan extension is
partitioned by the index map from the level of `U` to the given level.
Each part is the opposite of the category of étale neighborhoods of the
induced scheme map. In particular each part is filtered.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {J : Type} [SmallCategory J]

open Opposite

namespace LeftExtension

variable {X : J ⥤ Scheme.{u}} (n : J) (U : EtaleOpen X)

/-- The category indexing the pointwise left Kan extension at `U`. -/
abbrev Index := CostructuredArrow (levelInclusion X n).op (op U)

/-- Isolate the index of an arrow out of `U`. -/
def labels : Labeling (Index n U) (U.level ⟶ n) where
  label V := V.hom.unop.base
  invariant {V W} f := by
    have e := congrArg (fun g ↦ g.unop.base) (CostructuredArrow.w f)
    change W.hom.unop.base ≫ 𝟙 n = V.hom.unop.base at e
    exact e.symm.trans (Category.comp_id _)

variable {U n} (α : U.level ⟶ n)

/-- The arrows out of `U` with index map `α`, in the variance used
for left Kan extensions of presheaves. -/
abbrev Part := ((labels n U).part α).FullSubcategory

/-- The opposite of the category of étale neighborhoods of the map
`U ⟶ X[n]` determined by `α`. -/
abbrev Neighborhoods :=
  CostructuredArrow (Scheme.Etale.forget (X.obj n)).op (op (Over.mk (U.hom ≫ X.map α)))

/-- Forgetting the fixed label gives an ordinary étale neighborhood. -/
abbrev forgetLabel : Part α ⥤ Neighborhoods α where
  obj V := CostructuredArrow.mk (Y := V.obj.left) (Over.homMk V.obj.hom.unop.left (by
    have h := V.obj.hom.unop.w
    have hv : V.obj.hom.unop.base = α := V.property
    rw [hv] at h
    exact h)).op
  map {V W} f := CostructuredArrow.homMk f.hom.left (by
    apply Quiver.Hom.unop_inj
    apply CostructuredArrow.hom_ext
    exact congrArg (fun g ↦ g.unop.left) (CostructuredArrow.w f.hom))
  map_id _ := CostructuredArrow.hom_ext _ _ rfl
  map_comp _ _ := CostructuredArrow.hom_ext _ _ rfl

instance : (forgetLabel α).Faithful where
  map_injective h := ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _
    (by have hh := congrArg CostructuredArrow.Hom.left h; exact hh))

instance : (forgetLabel α).Full where
  map_surjective {V W} f := by
    refine ⟨ObjectProperty.homMk (CostructuredArrow.homMk f.left ?_),
      CostructuredArrow.hom_ext _ _ rfl⟩
    apply Quiver.Hom.unop_inj
    apply EtaleOpen.hom_ext
    · change W.obj.hom.unop.base ≫ 𝟙 n = V.obj.hom.unop.base
      exact (Category.comp_id _).trans
        ((show W.obj.hom.unop.base = α from W.property).trans V.property.symm)
    exact congrArg (fun g ↦ g.unop.left) (CostructuredArrow.w f)

instance : (forgetLabel α).EssSurj where
  mem_essImage W := by
    obtain ⟨V, t, rfl⟩ := CostructuredArrow.mk_surjective W
    let g : U ⟶ (levelInclusion X n).obj V.unop := ⟨α, t.unop.left, Over.w t.unop⟩
    exact ⟨⟨CostructuredArrow.mk (Y := V) g.op, rfl⟩, ⟨Iso.refl _⟩⟩

instance : (forgetLabel α).IsEquivalence := {}

/-- The part indexed by a single index map is filtered, since
forgetting the étale condition preserves finite limits. -/
instance : IsFiltered (Part α) := by
  have : RepresentablyFlat (Scheme.Etale.forget (X.obj n)) :=
    flat_of_preservesFiniteLimits _
  exact IsFiltered.of_equivalence (forgetLabel α).asEquivalence.symm

end LeftExtension

end EtaleHomotopy
