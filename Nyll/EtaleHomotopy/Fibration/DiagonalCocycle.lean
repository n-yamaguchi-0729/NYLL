/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Components.Basic
public import Nyll.EtaleHomotopy.Fibration.DiagonalTriangles
public import Nyll.EtaleHomotopy.Pro.FundamentalGroup.EdgeCocycle

/-!
# Edge cocycles on the diagonal of a simplicial hypercover

Restrict a cocycle to the zeroth row and the simplicial scheme of
vertices. The two triangles of a diagonal edge express its transport
as a product of a horizontal and a vertical transport, in either order.
In particular these two restrictions determine the cocycle.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u v

namespace EtaleHomotopy.EdgeCocycle

variable {G : Type v} [Group G] {X Y : SimplicialObject Scheme.{u}}
  (U : SimplicialHypercover X) (c : EdgeCocycle G (components.obj U.diagonal))

/-- Restriction to the zeroth row by horizontal degeneracies. -/
def vertical : EdgeCocycle G (components.obj (U.row (op ⦋0⦌)).simplicial) :=
  c.pullback (components.map U.verticalIn)

/-- Restriction to the simplicial scheme of vertices by vertical degeneracies. -/
def horizontal : EdgeCocycle G (components.obj U.vertices) :=
  c.pullback (components.map U.horizontalIn)

private theorem diagonal_triangle (e : ConnectedComponents (U.diagonal _⦋1⦌))
    {φ : U.diagonal _⦋1⦌ ⟶ U.diagonal _⦋2⦌} (h : φ ≫ U.diagonal.δ 1 = 𝟙 _) :
    c.c e = c.c (schemeComponents.map (φ ≫ U.diagonal.δ 0) e) *
      c.c (schemeComponents.map (φ ≫ U.diagonal.δ 2) e) := by
  have hδ (i : Fin 3) : (components.obj U.diagonal).δ i (schemeComponents.map φ e) =
      schemeComponents.map (φ ≫ U.diagonal.δ i) e := by
    rw [schemeComponents.map_comp]
    rfl
  have ht := c.cocycle (schemeComponents.map φ e)
  rw [hδ, hδ, hδ, h, schemeComponents.map_id] at ht
  exact ht

/-- First move vertically, then horizontally. -/
theorem diagonal_hv (e : ConnectedComponents (U.diagonal _⦋1⦌)) :
    c.c e = (horizontal U c).c (schemeComponents.map (U.verticalFace 0) e) *
      (vertical U c).c (schemeComponents.map (U.horizontalFace 1) e) := by
  have h := diagonal_triangle U c e U.triangle_hv_one
  rw [U.triangle_hv_zero, U.triangle_hv_two, schemeComponents.map_comp,
    schemeComponents.map_comp] at h
  exact h

/-- First move horizontally, then vertically. -/
theorem diagonal_vh (e : ConnectedComponents (U.diagonal _⦋1⦌)) :
    c.c e = (vertical U c).c (schemeComponents.map (U.horizontalFace 0) e) *
      (horizontal U c).c (schemeComponents.map (U.verticalFace 1) e) := by
  have h := diagonal_triangle U c e U.triangle_vh_one
  rw [U.triangle_vh_zero, U.triangle_vh_two, schemeComponents.map_comp,
    schemeComponents.map_comp] at h
  exact h

/-- The two restrictions give a commutative square of transports. -/
theorem diagonal_square (e : ConnectedComponents (U.diagonal _⦋1⦌)) :
    (horizontal U c).c (schemeComponents.map (U.verticalFace 0) e) *
      (vertical U c).c (schemeComponents.map (U.horizontalFace 1) e) =
    (vertical U c).c (schemeComponents.map (U.horizontalFace 0) e) *
      (horizontal U c).c (schemeComponents.map (U.verticalFace 1) e) :=
  (diagonal_hv U c e).symm.trans (diagonal_vh U c e)

/-- The two restrictions determine the original diagonal cocycle. -/
theorem diagonal_ext {d : EdgeCocycle G (components.obj U.diagonal)}
    (hv : vertical U c = vertical U d) (hh : horizontal U c = horizontal U d) : c = d := by
  refine EdgeCocycle.ext (funext fun e ↦ ?_)
  erw [diagonal_hv U c, diagonal_hv U d, hv, hh]

variable {U} {V : SimplicialHypercover Y} {f : X ⟶ Y}

/-- Vertical restriction commutes with pullback along a morphism of hypercovers. -/
theorem vertical_pullback (φ : U.Hom V f) (d : EdgeCocycle G (components.obj V.diagonal)) :
    vertical U (d.pullback (components.map φ.diagonal)) =
      (vertical V d).pullback (components.map (φ.app (op ⦋0⦌)).simplicial) := by
  unfold vertical
  rw [← pullback_comp, ← pullback_comp, ← components.map_comp, ← components.map_comp,
    φ.verticalIn]

/-- Horizontal restriction commutes with pullback along a morphism of hypercovers. -/
theorem horizontal_pullback (φ : U.Hom V f) (d : EdgeCocycle G (components.obj V.diagonal)) :
    horizontal U (d.pullback (components.map φ.diagonal)) =
      (horizontal V d).pullback (components.map φ.vertices) := by
  unfold horizontal
  rw [← pullback_comp, ← pullback_comp, ← components.map_comp, ← components.map_comp,
    φ.horizontalIn]

end EtaleHomotopy.EdgeCocycle
