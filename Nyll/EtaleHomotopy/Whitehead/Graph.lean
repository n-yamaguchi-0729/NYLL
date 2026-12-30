/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Whitehead.EnvelopeHomotopy

/-!
# Replacing a pointed simplicial map by its graph

The graph inclusion is a monomorphism, and projection onto the original
target has a canonical pointed section. The first factor retains the
source simplex, even when its image under the given map is degenerate.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead.Graph

variable (X Y : PointedSSet.{u})

/-- Enlarge the target by the cofree simplicial set of the source. -/
def target : PointedSSet.{u} :=
  Under.mk (lift (X.hom ≫ Envelope.inclusion X.right) Y.hom)

/-- Projection onto the factor given by the original target. -/
def projection : target X Y ⟶ Y :=
  Under.homMk (snd _ _) (lift_snd _ _)

/-- The map to the first factor. -/
abbrev first : (target X Y).right ⟶ envelope X.right :=
  fst _ _

theorem mark_first : (target X Y).hom ≫ first X Y = X.hom ≫ Envelope.inclusion X.right :=
  lift_fst _ _

/-- A pointed section of the projection. -/
def sectionMap : Y ⟶ target X Y :=
  Under.homMk (lift ((SSet.stdSimplex.isTerminalObj₀.from Y.right) ≫ X.hom ≫
    Envelope.inclusion X.right) (𝟙 Y.right)) (by
      have h : Y.hom ≫ SSet.stdSimplex.isTerminalObj₀.from Y.right = 𝟙 Δ[0] :=
        SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      erw [comp_lift, ← Category.assoc, h, Category.id_comp, Category.comp_id]
      rfl)

@[reassoc]
theorem sectionMap_projection : sectionMap X Y ≫ projection X Y = 𝟙 Y :=
  Under.UnderMorphism.ext (lift_snd _ _)

variable {X Y} (f : X ⟶ Y)

/-- The graph in the enlarged target. -/
def inclusion : X ⟶ target X Y :=
  Under.homMk (lift (Envelope.inclusion X.right) f.right) (by
    erw [comp_lift, Under.w]
    rfl)

@[reassoc]
theorem inclusion_first : (inclusion f).right ≫ first X Y = Envelope.inclusion X.right :=
  lift_fst _ _

@[reassoc]
theorem inclusion_projection : inclusion f ≫ projection X Y = f :=
  Under.UnderMorphism.ext (lift_snd _ _)

instance : Mono (inclusion f).right :=
  mono_of_mono_fac (inclusion_first f)

end EtaleHomotopy.Whitehead.Graph
