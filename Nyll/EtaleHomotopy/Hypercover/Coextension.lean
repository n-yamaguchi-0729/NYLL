/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.PowerDiagram
public import Nyll.EtaleHomotopy.Site.OverAdjunction

/-!
# Extending a hypercover of one row

The right adjoint to evaluation at a row takes the product of the base
changes along all operators into that row. This is the construction from
Friedlander's Proposition 1.5 applied in each hypercover degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace SimplicialHypercover

variable (X : SimplicialObject Scheme.{u}) (s : SimplexCategoryᵒᵖ) (U : Hypercover (X.obj s))

namespace Coextension

/-- One row in the coextension. -/
abbrev row (t : SimplexCategoryᵒᵖ) : Hypercover (X.obj t) :=
  Power.hypercover (fun a : t ⟶ s => X.map a) U

variable {r t w : SimplexCategoryᵒᵖ}

/-- Projection indexed by a base operator. -/
def proj (a : t ⟶ s) : (row X s U t).Hom U (X.map a) :=
  Power.projection _ _ a

/-- The projections together with the base determine maps to a row. -/
theorem hom_ext {S : Scheme.{u}} {n : ℕ} {a b : S ⟶ (row X s U t).obj n trivial}
    (e : a ≫ (row X s U t).π n trivial = b ≫ (row X s U t).π n trivial)
    (h : ∀ i : t ⟶ s, a ≫ (proj X s U i).app n trivial = b ≫ (proj X s U i).app n trivial) :
    a = b := Power.diagram_ext (fun i : t ⟶ s => X.map i) U e h

/-- The simplicial action on the coextension, by reindexing a finite product. -/
def operator (b : r ⟶ t) : (row X s U r).Hom (row X s U t) (X.map b) :=
  Power.diagramLift (fun a : t ⟶ s => X.map a) U (X.map b)
    (fun a => (proj X s U (b ≫ a)).changeBase (X.map_comp b a))

@[reassoc (attr := simp)]
theorem operator_proj (b : r ⟶ t) (a : t ⟶ s) (n : ℕ) :
    (operator X s U b).app n trivial ≫ (proj X s U a).app n trivial =
      (proj X s U (b ≫ a)).app n trivial :=
  Power.diagramLift_proj _ _ _ _ _ _

theorem operator_id (t : SimplexCategoryᵒᵖ) (n : ℕ) :
    (operator X s U (𝟙 t)).app n trivial = 𝟙 _ := by
  apply hom_ext X s U
  · rw [EtaleDiagram.Hom.w, X.map_id, Category.comp_id, Category.id_comp]
  intro i
  rw [operator_proj, Category.id_comp, Category.id_comp]

theorem operator_comp (b : r ⟶ t) (c : t ⟶ w) (n : ℕ) :
    (operator X s U (b ≫ c)).app n trivial =
      (operator X s U b).app n trivial ≫ (operator X s U c).app n trivial := by
  apply hom_ext X s U
  · rw [EtaleDiagram.Hom.w, X.map_comp, Category.assoc, EtaleDiagram.Hom.w,
      EtaleDiagram.Hom.w_assoc]
  intro i
  rw [operator_proj, Category.assoc, Category.assoc, operator_proj, operator_proj]

end Coextension

/-- The canonical coextension of a hypercover of a single row. -/
def coextend : SimplicialHypercover X where
  row := Coextension.row X s U
  map := Coextension.operator X s U
  map_id := Coextension.operator_id X s U
  map_comp a b := Coextension.operator_comp X s U a b

namespace Coextension

variable (V : SimplicialHypercover X)
  (φ : (V.row s).Hom U (𝟙 (X.obj s)))

/-- Component of the transpose of a map to the selected row. -/
def liftRow (t : SimplexCategoryᵒᵖ) : (V.row t).Hom (row X s U t) (𝟙 _) :=
  Power.diagramLift (fun a : t ⟶ s => X.map a) U (𝟙 _)
    (fun a => ((V.map a).comp φ).changeBase
      ((Category.comp_id _).trans (Category.id_comp _).symm))

@[reassoc (attr := simp)]
theorem liftRow_proj {t : SimplexCategoryᵒᵖ} (a : t ⟶ s) (n : ℕ) :
    (liftRow X s U V φ t).app n trivial ≫ (proj X s U a).app n trivial =
      (V.map a).app n trivial ≫ φ.app n trivial :=
  Power.diagramLift_proj _ _ _ _ _ _

theorem liftRow_naturality {r t : SimplexCategoryᵒᵖ} (b : r ⟶ t) (n : ℕ) :
    (V.map b).app n trivial ≫ (liftRow X s U V φ t).app n trivial =
      (liftRow X s U V φ r).app n trivial ≫ (operator X s U b).app n trivial := by
  apply hom_ext X s U
  · simp only [Category.assoc, EtaleDiagram.Hom.w, Category.comp_id,
      EtaleDiagram.Hom.w_assoc, Category.id_comp]
  intro a
  rw [Category.assoc, Category.assoc, liftRow_proj, operator_proj, liftRow_proj,
    V.map_comp, Category.assoc]

/-- Transpose a morphism to the selected row to a morphism of simplicial hypercovers. -/
def lift : V.Hom (coextend X s U) (𝟙 X) where
  app := liftRow X s U V φ
  naturality a n := liftRow_naturality X s U V φ a n

/-- The projection over the identity in the selected row. -/
def counit : ((coextend X s U).row s).Hom U (𝟙 (X.obj s)) :=
  (proj X s U (𝟙 s)).changeBase (X.map_id s)

end Coextension

end SimplicialHypercover

end EtaleHomotopy
