/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.VertexLift
public import Nyll.EtaleHomotopy.Descent.RefinementLevels
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.ExtensionByZero.ExactnessUnconditional

/-!
# The marked vertex hypercover in the source étale site

Compose the augmentation of the hypercover with the étale map of
the marked base to X. The bounded-degree factorization is then a
factorization by arrows of the small site of X.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Etale (smallEtaleCompose)
open scoped Simplicial

universe u

namespace EtaleHomotopy.RelativeHypercover

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y} [IsLocallyNoetherian Y]
  (t : T) (U : RelativeHypercover x f)

/-- Regard the ordinary hypercover of the marked base as a simplicial
scheme over X via étale composition. -/
def markedLevels : SimplicialObject X.Etale :=
  (U.markedVertexStage t).levels ⋙ smallEtaleCompose (U.markedBaseMap t)

/-- The projection to the selected simplices as an arrow in the small site. -/
def markedToNaive : U.markedLevels t ⟶ (U.naiveDiagram t).levels where
  app n := MorphismProperty.Over.homMk (P := @Etale) (Q := ⊤)
    (A := (U.markedLevels t).obj n) (B := (U.naiveDiagram t).levels.obj n)
    ((U.toNaiveDiagram t).app n.unop.len trivial) ((U.toNaiveDiagram t).w _ _)
  naturality _ _ d := MorphismProperty.Over.Hom.ext
    ((U.toNaiveDiagram t).naturality d.unop trivial trivial)

variable {U} {V : RelativeHypercover x f} (a : V ⟶ U)
  {n : ℕ} (h : SpecialHypercover.DegenerateAt t a.target n)

/-- A lift in a single degree in the small site. -/
def vertexLiftAt : (V.naiveDiagram t).levels _⦋n⦌ ⟶ U.markedLevels t _⦋n⦌ :=
  MorphismProperty.Over.homMk (P := @Etale) (Q := ⊤)
    (A := (V.naiveDiagram t).levels _⦋n⦌) (B := U.markedLevels t _⦋n⦌)
    (vertexLift t a h) (by
      change vertexLift t a h ≫ (U.markedVertexStage t).π n trivial ≫ U.markedBaseMap t =
        (V.naiveDiagram t).π n trivial
      rw [← (U.toNaiveDiagram t).w n trivial, vertexLift_toNaive_assoc, EtaleDiagram.Hom.w,
        Category.comp_id])

@[reassoc]
theorem vertexLiftAt_toNaive :
    vertexLiftAt t a h ≫ (U.markedToNaive t).app (op ⦋n⦌) =
      (naiveMap t a).levels.app (op ⦋n⦌) :=
  MorphismProperty.Over.Hom.ext (vertexLift_toNaive t a h)

@[reassoc]
theorem vertexLiftAt_naturality {m : ℕ} (hm : SpecialHypercover.DegenerateAt t a.target m)
    (d : ⦋m⦌ ⟶ ⦋n⦌) :
    (V.naiveDiagram t).levels.map d.op ≫ vertexLiftAt t a hm =
      vertexLiftAt t a h ≫ (U.markedLevels t).map d.op :=
  MorphismProperty.Over.Hom.ext (vertexLift_naturality t a h hm d)

end EtaleHomotopy.RelativeHypercover
