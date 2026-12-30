/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Descent.RefinementPowerSpecial
public import Nyll.EtaleHomotopy.Hypercover.RowAdjunction
public import Nyll.EtaleHomotopy.Hypercover.SimplicialProduct

/-!
# Extending special refinements from one row

Coextension out of a row preserves special maps. Pulling such a
coextension back along the unit of row evaluation realizes any given
special refinement of one row on a simplicial hypercover.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.SimplicialHypercover

variable {X : SimplicialObject Scheme.{u}} {s : SimplexCategoryᵒᵖ}

namespace Coextension

variable {U V : Hypercover (X.obj s)} (φ : U.Hom V (𝟙 (X.obj s)))

/-- The map of coextensions induced by a map of one row. -/
def map : (coextend X s U).Hom (coextend X s V) (𝟙 X) :=
  lift X s V (coextend X s U) (((counit X s U).comp φ).changeBase (Category.id_comp _))

@[reassoc]
theorem map_proj {t : SimplexCategoryᵒᵖ} (a : t ⟶ s) (n : ℕ) :
    ((map φ).app t).app n trivial ≫ (proj X s V a).app n trivial =
      (proj X s U a).app n trivial ≫ φ.app n trivial := by
  let g := ((counit X s U).comp φ).changeBase (Category.id_comp _)
  have h := liftRow_proj X s V (coextend X s U) g a n
  refine h.trans ?_
  change (operator X s U a).app n trivial ≫
    (proj X s U (𝟙 s)).app n trivial ≫ φ.app n trivial = _
  rw [operator_proj_assoc, Category.comp_id]

/-- Coextension preserves special maps. -/
theorem isSpecial_map (hφ : φ.IsSpecial) : (map φ).IsSpecial := by
  intro t
  exact Power.isSpecial_of_projections (fun a : t ⟶ s ↦ X.map a)
    (U := U) (V := V) φ ((map φ).app t) (fun j ↦ map_proj φ j) hφ

end Coextension

/-- Any prescribed special refinement of one row factors the row
restriction of a special refinement of the entire hypercover. -/
theorem exists_row_refinement (U : SimplicialHypercover X)
    {V : Hypercover (X.obj s)} (φ : V.Hom (U.row s) (𝟙 (X.obj s))) (hφ : φ.IsSpecial) :
    ∃ (W : SimplicialHypercover X) (ψ : W.Hom U (𝟙 X))
      (q : (W.row s).Hom V (𝟙 (X.obj s))), ψ.IsSpecial ∧
      ∀ n, q.app n trivial ≫ φ.app n trivial = (ψ.app s).app n trivial := by
  let a := Coextension.lift X s (U.row s) U (U.row s).toEtaleDiagram.id
  let b := Coextension.map (X := X) (s := s) φ
  have hb : b.IsSpecial := Coextension.isSpecial_map φ hφ
  let W := fiberProduct a b hb
  let ψ := fiberFst a b hb
  let w := fiberSnd a b hb
  let q := ((w.app s).comp (Coextension.counit X s V)).changeBase (Category.id_comp _)
  refine ⟨W, ψ, q, isSpecial_fiberFst a b hb, fun n ↦ ?_⟩
  have ha : (a.app s).app n trivial ≫ (Coextension.counit X s (U.row s)).app n trivial =
      𝟙 _ := Coextension.lift_counit X s (U.row s) U (U.row s).toEtaleDiagram.id n
  have hc : (b.app s).app n trivial ≫ (Coextension.counit X s (U.row s)).app n trivial =
      (Coextension.counit X s V).app n trivial ≫ φ.app n trivial :=
    Coextension.map_proj φ (𝟙 s) n
  have hw : (w.app s).app n trivial ≫ (b.app s).app n trivial =
      (ψ.app s).app n trivial ≫ (a.app s).app n trivial := (fiber_condition a b hb s n).symm
  change ((w.app s).app n trivial ≫ (Coextension.counit X s V).app n trivial) ≫ _ = _
  rw [Category.assoc, ← hc, ← Category.assoc, hw, Category.assoc, ha, Category.comp_id]

end EtaleHomotopy.SimplicialHypercover
