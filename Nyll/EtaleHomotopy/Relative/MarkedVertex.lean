/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.VertexStage
public import Nyll.EtaleHomotopy.Relative.NaiveDiagram

/-!
# The hypercover over the marked vertex component

Restrict the vertex hypercover to X ×_Y V₀*, where V₀* is the marked
component of the target vertex scheme. The projection into the source
then factors through the naive diagram.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy.RelativeHypercover

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y} [IsLocallyNoetherian Y]
  (t : T) (U : RelativeHypercover x f)

/-- Pull back the marked component of the target vertices to X. -/
abbrev markedBase : Scheme.{u} := pullback U.vertexProjection (U.target.markedOpen t 0).ι

/-- The inclusion of the marked part of the vertex base. -/
abbrev markedBaseInclusion : U.markedBase t ⟶ U.vertexBase :=
  pullback.fst U.vertexProjection (U.target.markedOpen t 0).ι

/-- Projection to the marked component of the target vertices. -/
abbrev markedBaseProjection : U.markedBase t ⟶ (U.target.markedOpen t 0 : Scheme.{u}) :=
  pullback.snd U.vertexProjection (U.target.markedOpen t 0).ι

/-- The étale structure morphism to X. -/
abbrev markedBaseMap : U.markedBase t ⟶ X := U.markedBaseInclusion t ≫ U.vertexBaseMap

theorem isPullback_markedBase :
    IsPullback (U.markedBaseMap t) (U.markedBaseProjection t) f
      ((U.target.markedOpen t 0).ι ≫ U.target.cover.π 0 trivial) :=
  (IsPullback.of_hasPullback _ _).paste_horiz
    (Hypercover.isPullback_pullMap f U.target.cover 0)

/-- The hypercover over the base-changed marked neighborhood. -/
abbrev markedVertexStage : Hypercover (U.markedBase t) :=
  Hypercover.pull (U.markedBaseInclusion t) U.vertexStage

/-- The projection to the source over X. -/
def markedVertexMap : (U.markedVertexStage t).Hom U.source.cover (U.markedBaseMap t) :=
  (Hypercover.pullMap (U.markedBaseInclusion t) U.vertexStage).comp U.vertexStageMap

/-- The marked vertex hypercover is given degreewise by the fiber
product with the degenerate simplices on the marked component. -/
theorem isPullback_markedVertex (n : ℕ) :
    IsPullback ((U.markedVertexStage t).π n trivial ≫ U.markedBaseProjection t)
      ((U.markedVertexMap t).app n trivial)
      ((U.target.markedOpen t 0).ι ≫ U.target.cover.totalDegeneracy n)
      (U.map.app n trivial) :=
  ((Hypercover.isPullback_pullMap (U.markedBaseInclusion t) U.vertexStage n).paste_horiz
    (IsPullback.of_hasPullback _ _).flip).paste_vert (U.isPullback_vertexStage n)

instance (n : ℕ) : Mono ((U.markedVertexMap t).app n trivial) :=
  (U.isPullback_markedVertex t n).mono_snd_of_mono

/-- Projection of the marked vertex hypercover to the selected simplices. -/
def toNaiveDiagram : (U.markedVertexStage t).toEtaleDiagram.Hom (U.naiveDiagram t)
    (U.markedBaseMap t) where
  app n _ := U.liftNaive t ((U.markedVertexMap t).app n trivial) fun z => by
    rw [← Scheme.Hom.comp_apply, ← (U.isPullback_markedVertex t n).w]
    let v := U.markedBaseProjection t ((U.markedVertexStage t).π n trivial z)
    have e : U.target.markedSimplex 0 ≫ U.target.cover.totalDegeneracy n =
        U.target.markedSimplex n := by rw [SpecialHypercover.markedSimplex_zero]; rfl
    rw [← e]
    exact congrArg (schemeComponents.map (U.target.cover.totalDegeneracy n))
      ((U.target.mem_markedOpen_iff t 0).mp v.property)
  w n _ := by
    change _ ≫ (U.naiveOpen t n).ι ≫ U.source.cover.π n trivial = _
    rw [liftNaive_ι_assoc, EtaleDiagram.Hom.w]
  naturality {m n} d _ _ := by
    dsimp only [naiveDiagram]
    apply (cancel_mono (U.naiveOpen t m).ι).mp
    rw [Category.assoc, liftNaive_ι, Category.assoc, naiveOperator_ι, liftNaive_ι_assoc,
      EtaleDiagram.Hom.naturality]

@[reassoc]
theorem toNaiveDiagram_ι (n : ℕ) :
    (U.toNaiveDiagram t).app n trivial ≫ (U.naiveOpen t n).ι =
      (U.markedVertexMap t).app n trivial :=
  IsOpenImmersion.lift_fac (U.naiveOpen t n).ι ((U.markedVertexMap t).app n trivial) _

end EtaleHomotopy.RelativeHypercover
