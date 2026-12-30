/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Hypercover.Relative

/-!
# Basic properties of special maps

Special maps compose. A special map into a hypercover makes its source a
hypercover, and conversely a diagram is a hypercover exactly when its
projection to the constant diagram is special.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X Y Z : Scheme.{u}}

namespace EtaleDiagram

variable {I : ℕ → Prop} [Downward I] {U : EtaleDiagram X I}
  {V : EtaleDiagram Y I} {W : EtaleDiagram Z I} {f : X ⟶ Y} {g : Y ⟶ Z}

/-- The identity is special. -/
theorem isSpecial_id (U : EtaleDiagram X I) : U.id.IsSpecial := by
  apply Hom.isSpecial_of_lift
  intro P i n hn b y e
  change b ≫ (U.prior n hn).id.matchingMap = y ≫ U.comparison n hn at e
  rw [matchingMap_id, Category.comp_id] at e
  exact ⟨y, e.symm, Category.comp_id _⟩

variable {φ : U.Hom V f} {ψ : V.Hom W g}

/-- The composite of special maps is special. -/
theorem Hom.IsSpecial.comp (hφ : φ.IsSpecial) (hψ : ψ.IsSpecial) :
    (φ.comp ψ).IsSpecial := by
  apply isSpecial_of_lift
  intro P i n hn b z e
  change b ≫ ((φ.prior n hn).comp (ψ.prior n hn)).matchingMap = _ at e
  rw [matchingMap_comp, ← Category.assoc] at e
  obtain ⟨y, hy, hz⟩ := hψ.exists_lift _ z e
  obtain ⟨x, hx, hxy⟩ := hφ.exists_lift b y hy.symm
  exact ⟨x, hx, by change x ≫ φ.app n hn ≫ ψ.app n hn = z; rw [← Category.assoc, hxy, hz]⟩

/-- Transport of specialness along equality of base maps. -/
theorem Hom.IsSpecial.changeBase (hφ : φ.IsSpecial) {f' : X ⟶ Y} (e : f = f') :
    (φ.changeBase e).IsSpecial := by
  subst f'
  exact hφ

/-- Surjectivity of the absolute matching map descends along a special map. -/
theorem Hom.IsSpecial.surjective_comparison (hφ : φ.IsSpecial)
    (n : ℕ) (hn : I n) (h : Surjective (V.comparison n hn)) :
    Surjective (U.comparison n hn) := by
  have := hφ n hn
  rw [← φ.relativeComparison_fst n hn]
  infer_instance

/-- The canonical map from a diagram to the constant diagram on the base. -/
def toBase (U : EtaleDiagram X I) : U.Hom (const X I) (𝟙 X) where
  app := U.π
  w _ _ := rfl
  naturality a hm hn := (U.map_π a hm hn).trans (Category.comp_id _).symm

/-- A diagram is a hypercover in the indicated degrees exactly when the projection
to its base is special. -/
theorem isSpecial_toBase_iff (U : EtaleDiagram X I) :
    U.toBase.IsSpecial ↔ ∀ n hn, Surjective (U.comparison n hn) := by
  constructor
  · intro h n hn
    apply h.surjective_comparison n hn
    exact surjective_of_geometric_lift _ fun P i t => by
      refine ⟨t ≫ ((const X I).prior n hn).matchingπ, ?_⟩
      apply matching_ext
      · rw [Category.assoc, comparison_π]
        exact Category.comp_id _
      · intro m a hm
        rw [Category.assoc, comparison_face]
        have e := ((const X I).prior n hn).face_π a hm
        exact (Category.comp_id _).trans (congrArg (t ≫ ·) (e.symm.trans (Category.comp_id _)))
  · intro h
    apply Hom.isSpecial_of_lift
    intro P i n hn b y e
    have := h n hn
    obtain ⟨x, hx⟩ := exists_geometric_lift (U.comparison n hn) b
    refine ⟨x, hx, ?_⟩
    have e' := congrArg (fun t => t ≫ ((const X I).prior n hn).matchingπ) e
    rw [Category.assoc, Hom.matchingMap_π, Category.comp_id, Category.assoc,
      comparison_π] at e'
    change x ≫ U.π n hn = y
    rw [← U.comparison_π, ← Category.assoc, hx, e']
    exact Category.comp_id _

end EtaleDiagram

namespace Hypercover

/-- A diagram admitting a special morphism to a hypercover is a hypercover. -/
def ofSpecial {U : EtaleDiagram X allDegrees} {V : Hypercover Y}
    {f : X ⟶ Y} {φ : U.Hom V.toEtaleDiagram f} (h : φ.IsSpecial) : Hypercover X where
  toEtaleDiagram := U
  surjective n := h.surjective_comparison n trivial (V.surjective n)

/-- The constant hypercover. -/
def const (X : Scheme.{u}) : Hypercover X where
  toEtaleDiagram := .const X allDegrees
  surjective n :=
    ((EtaleDiagram.const X allDegrees).isSpecial_toBase_iff.mp
      (EtaleDiagram.isSpecial_id _)) n trivial

/-- The augmentation of any hypercover is special. -/
theorem isSpecial_toBase (U : Hypercover X) : U.toBase.IsSpecial :=
  U.isSpecial_toBase_iff.mpr fun n _ => U.surjective n

end Hypercover

end EtaleHomotopy
