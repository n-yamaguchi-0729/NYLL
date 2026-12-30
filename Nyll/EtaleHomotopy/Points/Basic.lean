/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.IsSepClosed

/-!
# A small functorial family of geometric points

Friedlander, *Étale Homotopy of Simplicial Schemes*, pp. 33–34. A family of
test fields is fixed across all degrees and all maps. Its adequacy is a
condition on the schemes under consideration.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy

/-- A family of separably closed test fields in the universe of the schemes. -/
structure PointFamily where
  /-- Indices of the test fields. -/
  ι : Type u
  /-- The test fields. -/
  Ω : ι → Type u
  /-- Field structures on the test fields. -/
  [field : ∀ i, Field (Ω i)]
  /-- Each test field is separably closed. -/
  [sepClosed : ∀ i, IsSepClosed (Ω i)]

attribute [instance] PointFamily.field PointFamily.sepClosed

namespace PointFamily

variable (P : PointFamily.{u}) {X Y Z : Scheme.{u}}

/-- The source of geometric points of index `i`. -/
abbrev spec (i : P.ι) : Scheme.{u} := Spec (.of (P.Ω i))

/-- The point of a test spectrum. -/
abbrev pt (i : P.ι) : P.spec i := IsLocalRing.closedPoint (P.Ω i)

/-- The small set of marked geometric points of a scheme. -/
abbrev Point (X : Scheme.{u}) := Σ i : P.ι, P.spec i ⟶ X

/-- Push a geometric point forward without changing its test field. -/
def map (f : X ⟶ Y) (x : P.Point X) : P.Point Y := ⟨x.1, x.2 ≫ f⟩

@[simp]
theorem map_id (x : P.Point X) : P.map (𝟙 X) x = x := by
  simp only [map, Category.comp_id]

theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x : P.Point X) :
    P.map (f ≫ g) x = P.map g (P.map f x) := by
  simp only [map, Category.assoc]

/-- The scheme-theoretic point underlying a marked geometric point. -/
def image (x : P.Point X) : X := x.2 (P.pt x.1)

@[simp]
theorem image_map (f : X ⟶ Y) (x : P.Point X) : P.image (P.map f x) = f (P.image x) := rfl

/-- The test fields are large enough to see every point of `X`. -/
def Covers (X : Scheme.{u}) : Prop := Function.Surjective (P.image (X := X))

end PointFamily

end EtaleHomotopy
