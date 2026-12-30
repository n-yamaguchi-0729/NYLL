/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Functor.Flat
public import Mathlib.CategoryTheory.Sites.Over

/-!
# Neighborhoods in a slice site

A neighborhood above an object of a slice is a neighborhood of the
underlying object together with an arrow to the specified one. Thus
a flat continuous functor remains flat and continuous on slices.
-/

@[expose] public section

open CategoryTheory

namespace EtaleHomotopy.SliceNeighborhood

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {W : C}
  (p : Over (F.obj W))

/-- The fixed neighborhood corresponding to an object of the slice. -/
abbrev center : StructuredArrow p.left F := StructuredArrow.mk p.hom

/-- A neighborhood in the slice determines a refinement of the fixed neighborhood. -/
def toOver : StructuredArrow p (Over.post F) ⥤ Over (center F p) where
  obj a := Over.mk (StructuredArrow.homMk
    (f := StructuredArrow.mk (T := F) (Y := a.right.left) a.hom.left)
    a.right.hom (Over.w a.hom))
  map f := Over.homMk
    (StructuredArrow.homMk f.right.left (congrArg Over.Hom.left (StructuredArrow.w f)))
    (StructuredArrow.hom_ext _ _ (Over.w f.right))

/-- A refinement determines a neighborhood in the slice. -/
def ofOver : Over (center F p) ⥤ StructuredArrow p (Over.post F) where
  obj a := StructuredArrow.mk (Y := Over.mk a.hom.right)
    (Over.homMk a.left.hom (StructuredArrow.w a.hom))
  map f := StructuredArrow.homMk
    (Over.homMk f.left.right (congrArg StructuredArrow.Hom.right (Over.w f)))
    (Over.OverMorphism.ext (StructuredArrow.w f.left))

/-- The category of neighborhoods in a slice is itself a slice. -/
def equivalence : StructuredArrow p (Over.post F) ≌ Over (center F p) where
  functor := toOver F p
  inverse := ofOver F p
  unitIso := Iso.refl _
  counitIso := Iso.refl _
  functor_unitIso_comp X := ((toOver F p).map_id X =≫ 𝟙 _).trans (Category.comp_id _)

variable [RepresentablyFlat F]

/-- Restricting a flat functor to the slices preserves flatness. -/
theorem flat (W : C) : RepresentablyFlat (Over.post (X := W) F) where
  cofiltered p := IsCofiltered.of_equivalence (equivalence F p).symm

/-- The functor on slices is continuous for the induced topologies. -/
theorem continuous (W : C) {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [F.IsContinuous J K] : (Over.post F).IsContinuous (J.over W) (K.over (F.obj W)) := by
  have := flat F W
  exact Functor.isContinuous_iff_coverPreserving.mpr
    ((CoverPreserving.of_isContinuous F J K).overPost W)

end EtaleHomotopy.SliceNeighborhood
