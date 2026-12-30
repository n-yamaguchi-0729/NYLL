/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Map
public import Nyll.EtaleHomotopy.Pro.Projection

/-!
# Forgetting the base of a pro-object in a slice

For an inverse system of objects over `S`, the underlying system carries
a canonical map to the constant object `S`. A colimit class of maps
between underlying stages comes from the slice precisely when it respects
this structure map.
-/

@[expose] public section

open CategoryTheory

universe w t w' t' w'' t'' v u

namespace EtaleHomotopy.Pro.Slice

variable {C : Type u} [Category.{v} C]

variable {S : C} (U : Pro.{w, t} (Over S))

/-- Forget the structure maps to the base. -/
abbrev underlying : Pro.{w, t} C := mapObj (Over.forget S) U

/-- The structure map of the underlying inverse system, as a class. -/
noncomputable def structureClass : (underlying U).To S :=
  (underlying U).stage ((IsCofiltered.nonempty (C := U.I)).some)
    (U.diagram.obj ((IsCofiltered.nonempty (C := U.I)).some)).hom

/-- Every stage represents the structure map. -/
theorem structureClass_eq (i : U.I) :
    structureClass U = (underlying U).stage i (U.diagram.obj i).hom := by
  obtain ⟨k, a, b, _⟩ := IsCofilteredOrEmpty.cone_objs ((IsCofiltered.nonempty (C := U.I)).some) i
  exact (underlying U).stage_eq_iff.mpr ⟨k, a, b,
    (Over.w (U.diagram.map a)).trans (Over.w (U.diagram.map b)).symm⟩

/-- Forgetting the base does not identify different colimit classes. -/
theorem mapTo_injective (T : Over S) :
    Function.Injective (mapTo (Over.forget S) U (T := T)) := by
  intro x y h
  obtain ⟨i, f, rfl⟩ := U.exists_stage x
  obtain ⟨j, g, rfl⟩ := U.exists_stage y
  rw [mapTo_stage, mapTo_stage] at h
  obtain ⟨k, a, b, e⟩ := (underlying U).stage_eq_iff.mp h
  exact U.stage_eq_iff.mpr ⟨k, a, b, Over.OverMorphism.ext e⟩

/-- Forgetting the base gives a class compatible with structure maps. -/
theorem mapTo_over {T : Over S} (x : U.To T) :
    (underlying U).post T.hom (mapTo (Over.forget S) U x) = structureClass U := by
  obtain ⟨i, f, rfl⟩ := U.exists_stage x
  exact (congrArg ((underlying U).stage i) (Over.w f)).trans (structureClass_eq U i).symm

/-- Every class respecting the base is represented by a map in the slice.
Refining once suffices to make the compatibility an actual equality. -/
theorem exists_mapTo {T : Over S} (x : (underlying U).To T.left)
    (h : (underlying U).post T.hom x = structureClass U) :
    ∃ y : U.To T, mapTo (Over.forget S) U y = x := by
  obtain ⟨i, f, rfl⟩ := (underlying U).exists_stage x
  rw [post_stage, structureClass_eq U i] at h
  obtain ⟨k, a, e⟩ := (underlying U).stage_eq_iff_same.mp h
  have w : ((underlying U).diagram.map a ≫ f) ≫ T.hom = (U.diagram.obj k).hom :=
    (Category.assoc _ _ _).trans (e.trans (Over.w (U.diagram.map a)))
  exact ⟨U.stage k (Over.homMk _ w), (underlying U).stage_refine a f⟩

end EtaleHomotopy.Pro.Slice
