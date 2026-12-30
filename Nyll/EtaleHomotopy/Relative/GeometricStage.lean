/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.GeometricPoint

/-!
# The hypercover of the geometric fiber

For a relative stage `U → V` form the fiber product with the distinguished
simplicial point of `V`. Specialness of the map to the pulled-back target
makes this a hypercover of the scheme-theoretic fiber. In each degree
the resulting scheme is also the ordinary pullback over the indicated
simplex of `V`.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}

namespace Hypercover

@[reassoc]
theorem intoPull_pullMap {U : Hypercover X} {V : Hypercover Y}
    (φ : U.Hom V f) (n : ℕ) :
    (intoPull (U := U) (V := V) φ).app n trivial ≫ (pullMap f V).app n trivial =
      φ.app n trivial := by
  unfold intoPull
  erw [EtaleDiagram.fiberLift_snd]

end Hypercover

namespace RelativeHypercover

variable (U : RelativeHypercover x f)

/-- The relative structure map, regarded as a morphism of hypercovers over the source. -/
abbrev comparisonMap :
    U.source.cover.Hom (Hypercover.pull f U.target.cover) (𝟙 X) :=
  Hypercover.intoPull U.map

theorem isSpecial_comparisonMap : U.comparisonMap.IsSpecial :=
  (Hypercover.isSpecial_intoPull_iff (U := U.source.cover) (V := U.target.cover) U.map).mpr
    U.special

/-- Pull back the special comparison along the marked simplicial section. -/
def geometricCover : Hypercover (fiberBase x f) :=
  Hypercover.fiberProduct (U := Hypercover.const (fiberBase x f)) (V := U.source.cover)
    (W := Hypercover.pull f U.target.cover)
    (toPullMark x f U.target) U.comparisonMap U.isSpecial_comparisonMap

/-- The map from this hypercover to the original source hypercover. -/
def geometricProjection : U.geometricCover.Hom U.source.cover (fiberIncl x f) :=
  EtaleDiagram.fiberSnd (toPullMark x f U.target) U.comparisonMap

/-- Each degree is the ordinary pullback of the source simplex over the
distinguished simplex of the target. -/
theorem isPullback_geometric (n : ℕ) :
    IsPullback (U.geometricCover.π n trivial ≫ fiberProj x f)
      (U.geometricProjection.app n trivial) (U.target.markedSimplex n) (U.map.app n trivial) := by
  have h : IsPullback (U.geometricCover.π n trivial) (U.geometricProjection.app n trivial)
      ((toPullMark x f U.target).app n trivial) (U.comparisonMap.app n trivial) := by
    let a := (EtaleDiagram.fiberFst (toPullMark x f U.target) U.comparisonMap).app n trivial
    change IsPullback (a ≫ 𝟙 (fiberBase x f)) _ _ _
    erw [Category.comp_id]
    exact EtaleDiagram.isPullback_fiber _ _ _ _
  have e := h.paste_horiz (isPullback_toPullMark x f U.target n).flip
  rw [comparisonMap, Hypercover.intoPull_pullMap] at e
  exact e

/-- The lift on the scheme-theoretic fiber. -/
def geometricLift : T ⟶ U.geometricCover.obj 0 trivial :=
  (U.isPullback_geometric 0).lift (𝟙 T) U.source.lift
    (by rw [Category.id_comp, SpecialHypercover.markedSimplex_zero, U.w])

@[reassoc]
theorem geometricLift_projection :
    U.geometricLift ≫ U.geometricProjection.app 0 trivial = U.source.lift :=
  IsPullback.lift_snd _ _ _ _

/-- The hypercover of the fiber, with its induced marking. -/
def geometricStage : SpecialHypercover (fiberPoint x f) where
  cover := U.geometricCover
  lift := U.geometricLift
  over := by
    apply pullback.hom_ext
    · change (U.geometricLift ≫ U.geometricCover.π 0 trivial) ≫ fiberIncl x f =
        fiberPoint x f ≫ fiberIncl x f
      rw [Category.assoc, ← U.geometricProjection.w, geometricLift_projection_assoc,
        U.source.over, fiberPoint_incl]
    · change (U.geometricLift ≫ U.geometricCover.π 0 trivial) ≫ fiberProj x f =
        fiberPoint x f ≫ fiberProj x f
      rw [Category.assoc, fiberPoint_proj]
      exact IsPullback.lift_fst _ _ _ _

end RelativeHypercover

end EtaleHomotopy
