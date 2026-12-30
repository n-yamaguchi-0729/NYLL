/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.MarkedVertex
public import Nyll.EtaleHomotopy.Relative.MarkedDegenerate
public import Nyll.EtaleHomotopy.Relative.NaiveRestriction

/-!
# Factor a refinement through an ordinary hypercover in bounded degrees

A relative map whose target is degenerate on the marked components in
degrees through n gives a map of naive diagrams factoring through the
marked vertex hypercover in those degrees. The lifts commute with every
operator between the prescribed dimensions.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy.RelativeHypercover

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y} [IsLocallyNoetherian Y]
  (t : T) (U : RelativeHypercover x f) (n : ℕ)

/-- Projection from the naive diagram to the target component. -/
def naiveTarget : (U.naiveOpen t n : Scheme.{u}) ⟶ (U.target.markedOpen t n : Scheme.{u}) :=
  IsOpenImmersion.lift (U.target.markedOpen t n).ι
    ((U.naiveOpen t n).ι ≫ U.map.app n trivial) (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      exact z.property)

@[reassoc]
theorem naiveTarget_ι :
    U.naiveTarget t n ≫ (U.target.markedOpen t n).ι =
      (U.naiveOpen t n).ι ≫ U.map.app n trivial :=
  IsOpenImmersion.lift_fac _ _ _

instance : Mono ((U.toNaiveDiagram t).app n trivial) :=
  mono_of_mono_fac (U.toNaiveDiagram_ι t n)

variable {U n} {V : RelativeHypercover x f} (a : V ⟶ U)

/-- The first vertex of the image of a selected simplex. -/
def imageVertex (n : ℕ) :
    (V.naiveOpen t n : Scheme.{u}) ⟶ (U.target.markedOpen t 0 : Scheme.{u}) :=
  IsOpenImmersion.lift (U.target.markedOpen t 0).ι
    (V.naiveTarget t n ≫ (V.target.markedOpen t n).ι ≫
      a.target.map.down.app n trivial ≫ U.target.cover.firstVertex n) (by
        rw [Scheme.Opens.range_ι]
        rintro _ ⟨z, rfl⟩
        apply (U.target.mem_markedOpen_iff t 0).mpr
        have e : V.target.markedSimplex n ≫ a.target.map.down.app n trivial ≫
            U.target.cover.firstVertex n = U.target.markedSimplex 0 := by
          rw [SpecialHypercover.map_markedSimplex_assoc, EtaleDiagram.firstVertex,
            SpecialHypercover.markedSimplex_map]
        rw [← e]
        exact congrArg (schemeComponents.map (a.target.map.down.app n trivial ≫
          U.target.cover.firstVertex n)) ((V.target.mem_markedOpen_iff t n).mp
            (V.naiveTarget t n z).property))

theorem imageVertex_ι (n : ℕ) :
    imageVertex t a n ≫ (U.target.markedOpen t 0).ι =
      V.naiveTarget t n ≫ (V.target.markedOpen t n).ι ≫
        a.target.map.down.app n trivial ≫ U.target.cover.firstVertex n :=
  IsOpenImmersion.lift_fac _ _ _

variable (h : SpecialHypercover.DegenerateAt t a.target n)

include h in
theorem imageVertex_condition :
    imageVertex t a n ≫ (U.target.markedOpen t 0).ι ≫ U.target.cover.totalDegeneracy n =
      ((V.naiveOpen t n).ι ≫ a.source.map.down.app n trivial) ≫ U.map.app n trivial := by
  rw [← Category.assoc, imageVertex_ι, Category.assoc, Category.assoc, Category.assoc,
    h.firstVertex, naiveTarget_ι_assoc, Category.assoc, a.square.w]

/-- The factorization in a single degree. -/
def vertexLift : (V.naiveDiagram t).obj n trivial ⟶ (U.markedVertexStage t).obj n trivial :=
  (U.isPullback_markedVertex t n).lift (imageVertex t a n)
    ((V.naiveOpen t n).ι ≫ a.source.map.down.app n trivial) (imageVertex_condition t a h)

@[reassoc]
theorem vertexLift_projection :
    vertexLift t a h ≫ (U.markedVertexMap t).app n trivial =
      (V.naiveOpen t n).ι ≫ a.source.map.down.app n trivial :=
  IsPullback.lift_snd _ _ _ _

@[reassoc]
theorem vertexLift_toNaive :
    vertexLift t a h ≫ (U.toNaiveDiagram t).app n trivial = (naiveMap t a).app n trivial := by
  apply (cancel_mono (U.naiveOpen t n).ι).mp
  exact (Category.assoc _ _ _).trans
    ((congrArg (vertexLift t a h ≫ ·) (U.toNaiveDiagram_ι t n)).trans
      ((vertexLift_projection t a h).trans (naiveMap_ι t a n).symm))

/-- Compatibility of the factorizations with all simplicial operators. -/
theorem vertexLift_naturality {m : ℕ} (hm : SpecialHypercover.DegenerateAt t a.target m)
    (d : ⦋m⦌ ⟶ ⦋n⦌) :
    (V.naiveDiagram t).map d trivial trivial ≫ vertexLift t a hm =
      vertexLift t a h ≫ (U.markedVertexStage t).map d trivial trivial := by
  apply (cancel_mono ((U.toNaiveDiagram t).app m trivial)).mp
  rw [Category.assoc, vertexLift_toNaive, Category.assoc,
    (U.toNaiveDiagram t).naturality d trivial trivial, vertexLift_toNaive_assoc,
    EtaleDiagram.Hom.naturality]

end EtaleHomotopy.RelativeHypercover
