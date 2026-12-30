/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Prism.Singular

/-!
# Geometric prisms of simplicial cylinders

The maps obtained by gluing singular simplices commute with the
simplicial operators and restrict to the prescribed endpoints.
-/

@[expose] public section

open CategoryTheory Convexity MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Prism

variable {X : SSet.{u}} {Y : TopCat.{u}} {n m k : ℕ}

variable (K : X ⊗ Δ[1] ⟶ TopCat.toSSet.obj Y) (x : X _⦋n⦌)

/-- The map on a geometric prism obtained by triangulation. -/
noncomputable def realize : C(StdSimplex ℝ (Fin (n + 1)) × unitInterval, Y) :=
  (singularFamily K x).descend

/-- Computation of the glued map on a single simplex. -/
theorem realize_chart (g : Fin (m + 1) →o Fin (n + 1) × Fin 2)
    (s : StdSimplex ℝ (Fin (m + 1))) :
    realize K x (chart g s) =
      Y.toSSetObjEquiv _ (K.app _ (cylinderSimplex x g)) s :=
  (singularFamily K x).descend_chart g s

/-- Prism maps are natural under all simplicial operators. -/
theorem realize_naturality (a : ⦋m⦌ ⟶ ⦋n⦌)
    (z : StdSimplex ℝ (Fin (m + 1)) × unitInterval) :
    realize K (X.map a.op x) z =
      realize K x (z.1.map (SimplexCategory.Hom.toOrderHom a), z.2) := by
  obtain ⟨k, g, s, rfl⟩ := exists_chart z
  rw [← chart_baseChange, realize_chart, realize_chart, cylinderSimplex_baseChange]

/-- Restriction to the lower face. -/
theorem realize_zero (s : StdSimplex ℝ (Fin (n + 1))) :
    realize K x (s, 0) = Y.toSSetObjEquiv _ ((SSet.ι₀ ≫ K).app _ x) s := by
  have h : cylinderSimplex x (layer n 0) = SSet.ι₀.app _ x := by
    apply Prod.ext
    · change X.map (𝟙 (op ⦋n⦌)) x = x
      rw [X.map_id]
      rfl
    · rfl
  rw [← chart_layer_zero, realize_chart, h]
  rfl

/-- Restriction to the upper face. -/
theorem realize_one (s : StdSimplex ℝ (Fin (n + 1))) :
    realize K x (s, 1) = Y.toSSetObjEquiv _ ((SSet.ι₁ ≫ K).app _ x) s := by
  have h : cylinderSimplex x (layer n 1) = SSet.ι₁.app _ x := by
    apply Prod.ext
    · change X.map (𝟙 (op ⦋n⦌)) x = x
      rw [X.map_id]
      rfl
    · rfl
  rw [← chart_layer_one, realize_chart, h]
  rfl

end EtaleHomotopy.Prism
