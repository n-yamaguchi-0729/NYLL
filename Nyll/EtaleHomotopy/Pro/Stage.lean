/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Object

/-!
# Maps from a pro-object to a single object

The colimit over the opposite indexing category is computed as
`Functor.ColimitType`. This allows the index universe to be larger than
the morphism universe of the target category, without assuming any
extra smallness. Equality is exactly agreement at a common refinement.
-/

@[expose] public section

open CategoryTheory Opposite

universe w t v u

namespace EtaleHomotopy.Pro

variable {C : Type u} [Category.{v} C]

variable (X : Pro.{w, t} C)

/-- The directed diagram of maps from individual stages to `T`. -/
def stageDiagram (T : C) : X.Iᵒᵖ ⥤ Type v :=
  X.diagram.op ⋙ yoneda.obj T

/-- Maps into a fixed object, modulo refinement in the source. -/
abbrev To (T : C) : Type (max w v) := (X.stageDiagram T).ColimitType

variable {T : C}

/-- The colimit class of a map defined at a single stage. -/
def stage (i : X.I) (f : X.diagram.obj i ⟶ T) : X.To T :=
  (X.stageDiagram T).ιColimitType (op i) f

/-- Every map into a single object has a representative at one stage. -/
theorem exists_stage (x : X.To T) : ∃ i f, X.stage i f = x := by
  obtain ⟨i, f, h⟩ := (X.stageDiagram T).ιColimitType_jointly_surjective x
  exact ⟨i.unop, f, h⟩

/-- Refining the stage does not change the colimit class. -/
@[simp]
theorem stage_refine {i i' : X.I} (a : i ⟶ i') (f : X.diagram.obj i' ⟶ T) :
    X.stage i (X.diagram.map a ≫ f) = X.stage i' f :=
  (X.stageDiagram T).ιColimitType_map a.op f

/-- Two representatives agree precisely when they agree after a common
refinement. The two refinement arrows need not coincide. -/
theorem stage_eq_iff {i i' : X.I} {f : X.diagram.obj i ⟶ T} {g : X.diagram.obj i' ⟶ T} :
    X.stage i f = X.stage i' g ↔
      ∃ (k : X.I) (a : k ⟶ i) (b : k ⟶ i'), X.diagram.map a ≫ f = X.diagram.map b ≫ g := by
  refine ((X.stageDiagram T).ιColimitType_eq_iff_of_isFiltered
    (j := op i) (j' := op i') f g).trans ?_
  constructor
  · rintro ⟨k, a, b, h⟩
    exact ⟨k.unop, a.unop, b.unop, h⟩
  · rintro ⟨k, a, b, h⟩
    exact ⟨op k, a.op, b.op, h⟩

/-- For maps defined at the same stage one can use a single
refinement arrow to test equality. -/
theorem stage_eq_iff_same {i : X.I} {f g : X.diagram.obj i ⟶ T} :
    X.stage i f = X.stage i g ↔
      ∃ (k : X.I) (a : k ⟶ i), X.diagram.map a ≫ f = X.diagram.map a ≫ g := by
  refine ((X.stageDiagram T).ιColimitType_eq_iff_of_isFiltered' (j := op i) f g).trans ?_
  constructor
  · rintro ⟨k, a, h⟩
    exact ⟨k.unop, a.unop, h⟩
  · rintro ⟨k, a, h⟩
    exact ⟨op k, a.op, h⟩

/-- Define a function on classes of maps by a formula on representatives
which is unchanged by precomposition with transition maps. -/
def desc {S : Type*} (d : ∀ i, (X.diagram.obj i ⟶ T) → S)
    (h : ∀ {i i' : X.I} (a : i ⟶ i') (f : X.diagram.obj i' ⟶ T),
      d i (X.diagram.map a ≫ f) = d i' f) : X.To T → S :=
  (X.stageDiagram T).descColimitType
    { pt := S
      ι i := d i.unop
      ι_naturality a := funext (h a.unop) }

/-- Compute a function defined on representatives. -/
@[simp]
theorem desc_stage {S : Type*} (d : ∀ i, (X.diagram.obj i ⟶ T) → S)
    (h : ∀ {i i' : X.I} (a : i ⟶ i') (f : X.diagram.obj i' ⟶ T),
      d i (X.diagram.map a ≫ f) = d i' f) (i : X.I) (f : X.diagram.obj i ⟶ T) :
    X.desc d h (X.stage i f) = d i f := rfl

end EtaleHomotopy.Pro
