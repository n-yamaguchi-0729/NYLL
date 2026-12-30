/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.TotalDegeneracy
public import Nyll.EtaleHomotopy.Relative.GeometricStage

/-!
# The hypercover over the scheme of target vertices

For a relative hypercover U → V over f, pull the source back along the
totally degenerate simplices of V. The result is an ordinary hypercover
over X ×_Y V₀, an étale scheme over X. Its projection to U is a monomorphism
in each degree.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace EtaleHomotopy

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}

namespace Hypercover

variable (U : Hypercover X)

/-- The simplicial map given by the totally degenerate simplices. -/
def fromVertices : (const (U.obj 0 trivial)).Hom U (U.π 0 trivial) where
  app n _ := U.totalDegeneracy n
  w n _ := (U.totalDegeneracy_π n).trans (Category.id_comp _).symm
  naturality d _ _ := (Category.id_comp _).trans (U.totalDegeneracy_map d).symm

/-- Base change of hypercovers commutes with total degeneracy. -/
theorem isPullback_degeneracy (f : X ⟶ Y) (V : Hypercover Y) (n : ℕ) :
    IsPullback ((pull f V).totalDegeneracy n) ((pullMap f V).app 0 trivial)
      ((pullMap f V).app n trivial) (V.totalDegeneracy n) := by
  have e : (pull f V).totalDegeneracy n ≫ (pullMap f V).app n trivial =
      (pullMap f V).app 0 trivial ≫ V.totalDegeneracy n :=
    (pullMap f V).naturality _ trivial trivial
  refine IsPullback.of_right ?_ e (isPullback_pullMap f V n)
  rw [EtaleDiagram.totalDegeneracy_π, EtaleDiagram.totalDegeneracy_π]
  exact isPullback_pullMap f V 0

end Hypercover

namespace RelativeHypercover

variable (U : RelativeHypercover x f)

/-- The scheme of vertices of the target, pulled back to the source base. -/
abbrev vertexBase : Scheme.{u} := (Hypercover.pull f U.target.cover).obj 0 trivial

/-- Structure morphism to the source base. -/
abbrev vertexBaseMap : U.vertexBase ⟶ X := (Hypercover.pull f U.target.cover).π 0 trivial

/-- Projection to the target vertex scheme. -/
abbrev vertexProjection : U.vertexBase ⟶ U.target.cover.obj 0 trivial :=
  (Hypercover.pullMap f U.target.cover).app 0 trivial

/-- Restriction to the totally degenerate simplices of the target. -/
def vertexStage : Hypercover U.vertexBase :=
  Hypercover.fiberProduct (U := Hypercover.const U.vertexBase) (V := U.source.cover)
    (W := Hypercover.pull f U.target.cover) (Hypercover.pull f U.target.cover).fromVertices
    U.comparisonMap U.isSpecial_comparisonMap

/-- Forget the chosen target vertex. -/
def vertexStageMap : U.vertexStage.Hom U.source.cover U.vertexBaseMap :=
  EtaleDiagram.fiberSnd (Hypercover.pull f U.target.cover).fromVertices U.comparisonMap

/-- The scheme of simplices over the target vertices is a pullback. -/
theorem isPullback_vertexStage (n : ℕ) :
    IsPullback (U.vertexStage.π n trivial ≫ U.vertexProjection)
      (U.vertexStageMap.app n trivial) (U.target.cover.totalDegeneracy n)
      (U.map.app n trivial) := by
  have h : IsPullback (U.vertexStage.π n trivial) (U.vertexStageMap.app n trivial)
      ((Hypercover.pull f U.target.cover).totalDegeneracy n) (U.comparisonMap.app n trivial) := by
    let a := (EtaleDiagram.fiberFst (Hypercover.pull f U.target.cover).fromVertices
      U.comparisonMap).app n trivial
    change IsPullback (a ≫ 𝟙 U.vertexBase) _ _ _
    erw [Category.comp_id]
    exact EtaleDiagram.isPullback_fiber _ _ _ _
  have e := h.paste_horiz (Hypercover.isPullback_degeneracy f U.target.cover n).flip
  rw [comparisonMap, Hypercover.intoPull_pullMap] at e
  exact e

instance (n : ℕ) : Mono (U.vertexStageMap.app n trivial) :=
  (U.isPullback_vertexStage n).flip.mono_fst_of_mono

end RelativeHypercover

end EtaleHomotopy
