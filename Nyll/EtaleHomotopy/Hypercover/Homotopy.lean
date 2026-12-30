/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Ordinary

/-!
# Homotopy over a simplicial base

In Friedlander's Definition 3.3 the homotopy parameter runs in the hypercover
direction. We give the map on each copy of the source indexed by a simplex
of the standard interval. The two endpoint maps have the same base map.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace EtaleDiagram

variable {X Y : Scheme.{u}} {U : EtaleDiagram X allDegrees} {V : EtaleDiagram Y allDegrees}
  {f : X ⟶ Y}

/-- A simplicial homotopy of augmented maps over a fixed base morphism. -/
structure Homotopy (φ ψ : U.Hom V f) where
  /-- The homotopy evaluated at an interval simplex. -/
  app (n : ℕ) (a : ⦋n⦌ ⟶ ⦋1⦌) : U.obj n trivial ⟶ V.obj n trivial
  /-- Compatibility with the augmentation. -/
  w (n : ℕ) (a : ⦋n⦌ ⟶ ⦋1⦌) : app n a ≫ V.π n trivial = U.π n trivial ≫ f
  /-- Compatibility with all vertical simplicial operators. -/
  naturality : ∀ {m n : ℕ} (b : ⦋m⦌ ⟶ ⦋n⦌) (a : ⦋n⦌ ⟶ ⦋1⦌),
    U.map b trivial trivial ≫ app m (b ≫ a) = app n a ≫ V.map b trivial trivial
  /-- The first endpoint. -/
  zero (n : ℕ) : app n (SimplexCategory.const ⦋n⦌ ⦋1⦌ 0) = φ.app n trivial
  /-- The second endpoint. -/
  one (n : ℕ) : app n (SimplexCategory.const ⦋n⦌ ⦋1⦌ 1) = ψ.app n trivial

attribute [reassoc (attr := simp)] Homotopy.w Homotopy.zero Homotopy.one
attribute [reassoc] Homotopy.naturality

end EtaleDiagram

namespace SimplicialHypercover

variable {X Y : SimplicialObject Scheme.{u}} {U : SimplicialHypercover X}
  {V : SimplicialHypercover Y} {f : X ⟶ Y}

/-- A homotopy of maps of simplicial hypercovers, compatible in the base direction. -/
structure Homotopy (φ ψ : U.Hom V f) where
  /-- A vertical homotopy on each row. -/
  app (s : SimplexCategoryᵒᵖ) : EtaleDiagram.Homotopy (φ.app s) (ψ.app s)
  /-- Compatibility with horizontal simplex operators. -/
  naturality : ∀ {s t : SimplexCategoryᵒᵖ} (b : s ⟶ t) (n : ℕ) (a : ⦋n⦌ ⟶ ⦋1⦌),
    (U.map b).app n trivial ≫ (app t).app n a = (app s).app n a ≫ (V.map b).app n trivial

attribute [reassoc] Homotopy.naturality

end SimplicialHypercover

end EtaleHomotopy
