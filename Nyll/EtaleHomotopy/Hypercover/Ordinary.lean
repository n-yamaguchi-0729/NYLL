/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Rigid

/-!
# Étale hypercovers of schemes and simplicial schemes

Friedlander, *Étale homotopy of simplicial schemes*, §3. A hypercover of a scheme
has surjective matching maps in all degrees, including degree zero. A hypercover of
a simplicial scheme is a compatible family of such hypercovers, one for each level.
Its diagonal has a natural augmentation to the given simplicial scheme.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

/-- An étale hypercover of a scheme. -/
structure Hypercover (X : Scheme.{u}) extends EtaleDiagram X allDegrees where
  /-- Every compatible boundary lifts locally, including the empty boundary. -/
  surjective (n : ℕ) : Surjective (toEtaleDiagram.comparison n trivial)

/-- Forget the marked lifts on a rigid hypercover. -/
def RigidHypercover.toHypercover {P : PointFamily.{u}} {X : Scheme.{u}}
    (U : RigidHypercover P X) (h : P.Covers X) : Hypercover X where
  toEtaleDiagram := U.toEtaleDiagram
  surjective n := U.surjective_comparison h n trivial

/-- A morphism of hypercovers over a fixed morphism of schemes. -/
abbrev Hypercover.Hom {X Y : Scheme.{u}} (U : Hypercover X) (V : Hypercover Y) (f : X ⟶ Y) :=
  U.toEtaleDiagram.Hom V.toEtaleDiagram f

/-- A hypercover of a simplicial scheme, with the base degree indexing the rows. -/
structure SimplicialHypercover (X : SimplicialObject Scheme.{u}) where
  /-- The hypercover of each level. -/
  row (s : SimplexCategoryᵒᵖ) : Hypercover (X.obj s)
  /-- Compatibility of the rows along simplex operators. -/
  map {s t : SimplexCategoryᵒᵖ} (a : s ⟶ t) : (row s).Hom (row t) (X.map a)
  /-- Identity operators act trivially. -/
  map_id (s : SimplexCategoryᵒᵖ) (n : ℕ) : (map (𝟙 s)).app n trivial = 𝟙 _
  /-- Composition in the base acts by composition on every level of the rows. -/
  map_comp {s t u : SimplexCategoryᵒᵖ} (a : s ⟶ t) (b : t ⟶ u) (n : ℕ) :
    (map (a ≫ b)).app n trivial = (map a).app n trivial ≫ (map b).app n trivial

namespace SimplicialHypercover

variable {X Y Z : SimplicialObject Scheme.{u}}

/-- The diagonal simplicial scheme of a hypercover. -/
def diagonal (U : SimplicialHypercover X) : SimplicialObject Scheme.{u} where
  obj s := (U.row s).obj s.unop.len trivial
  map {s t} a := (U.map a).app s.unop.len trivial ≫ (U.row t).map a.unop trivial trivial
  map_id s := by
    rw [U.map_id, Category.id_comp]
    exact (U.row s).map_id s.unop.len trivial
  map_comp {s t r} a b := by
    change (U.map (a ≫ b)).app _ trivial ≫
        (U.row r).map (b.unop ≫ a.unop) trivial trivial = _
    rw [U.map_comp, (U.row r).map_comp b.unop a.unop trivial trivial trivial,
      Category.assoc, Category.assoc, (U.map b).naturality_assoc a.unop]

/-- The augmentation from the diagonal to the simplicial base. -/
def augmentation (U : SimplicialHypercover X) : U.diagonal ⟶ X where
  app s := (U.row s).π s.unop.len trivial
  naturality s t a := by
    change ((U.map a).app _ trivial ≫ (U.row t).map a.unop trivial trivial) ≫ _ = _
    rw [Category.assoc, (U.row t).map_π]
    exact (U.map a).w s.unop.len trivial

/-- Maps of hypercovers of simplicial schemes over an arbitrary base map. -/
@[ext]
structure Hom (U : SimplicialHypercover X) (V : SimplicialHypercover Y) (f : X ⟶ Y) where
  /-- The maps between corresponding rows. -/
  app (s : SimplexCategoryᵒᵖ) : (U.row s).Hom (V.row s) (f.app s)
  /-- Naturality in the base degree. -/
  naturality : ∀ {s t : SimplexCategoryᵒᵖ} (a : s ⟶ t) (n : ℕ),
    (U.map a).app n trivial ≫ (app t).app n trivial =
      (app s).app n trivial ≫ (V.map a).app n trivial

attribute [reassoc] Hom.naturality

variable {U : SimplicialHypercover X} {V : SimplicialHypercover Y}
  {W : SimplicialHypercover Z} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- The identity on a simplicial hypercover. -/
def id (U : SimplicialHypercover X) : U.Hom U (𝟙 X) where
  app s := (U.row s).toEtaleDiagram.id
  naturality _ _ := by
    change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
    rw [Category.id_comp, Category.comp_id]

/-- Composition of morphisms of simplicial hypercovers. -/
def Hom.comp (φ : U.Hom V f) (ψ : V.Hom W g) : U.Hom W (f ≫ g) where
  app s := (φ.app s).comp (ψ.app s)
  naturality a n := by
    change _ ≫ (_ ≫ _) = (_ ≫ _) ≫ _
    rw [φ.naturality_assoc, ψ.naturality, Category.assoc]

/-- The morphism of diagonal simplicial schemes induced by a map of hypercovers. -/
def Hom.diagonal (φ : U.Hom V f) : U.diagonal ⟶ V.diagonal where
  app s := (φ.app s).app s.unop.len trivial
  naturality s t a := by
    change ((U.map a).app s.unop.len trivial ≫ (U.row t).map a.unop trivial trivial) ≫
      (φ.app t).app t.unop.len trivial = (φ.app s).app s.unop.len trivial ≫
        (V.map a).app s.unop.len trivial ≫ (V.row t).map a.unop trivial trivial
    rw [Category.assoc, (φ.app t).naturality]
    exact φ.naturality_assoc a s.unop.len _

/-- The induced map on diagonals lies over the original base map. -/
@[reassoc]
theorem Hom.diagonal_augmentation (φ : U.Hom V f) :
    φ.diagonal ≫ V.augmentation = U.augmentation ≫ f := by
  ext s : 1
  exact (φ.app s).w s.unop.len trivial

/-- Diagonals carry identity maps to identity maps. -/
@[simp]
theorem diagonal_id (U : SimplicialHypercover X) : U.id.diagonal = 𝟙 U.diagonal := rfl

/-- Diagonals preserve composition. -/
@[simp]
theorem Hom.diagonal_comp (φ : U.Hom V f) (ψ : V.Hom W g) :
    (φ.comp ψ).diagonal = φ.diagonal ≫ ψ.diagonal := rfl

end SimplicialHypercover

end EtaleHomotopy
