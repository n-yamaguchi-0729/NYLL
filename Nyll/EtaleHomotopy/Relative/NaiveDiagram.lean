/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.MarkedOpen

/-!
# A diagram of étale schemes representing the naive fiber

The preimages of the marked components assemble into a simplicial
scheme over X. A square on any two levels preserving the marking on
the target gives a map between the selected opens.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped Simplicial

universe u

namespace EtaleHomotopy.RelativeHypercover

variable {X Y T S : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y}
  [IsLocallyNoetherian Y] (t : T) (U : RelativeHypercover x f) {n : ℕ}

/-- Lift to the preimage of the marked component. -/
def liftNaive (g : S ⟶ U.source.cover.obj n trivial)
    (h : ∀ z, ConnectedComponents.mk (U.map.app n trivial (g z)) =
      ConnectedComponents.mk (U.target.markedSimplex n t)) :
    S ⟶ (U.naiveOpen t n : Scheme.{u}) :=
  IsOpenImmersion.lift (U.naiveOpen t n).ι g (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    exact (U.mem_naiveOpen_iff t n).mpr (h z))

@[reassoc]
theorem liftNaive_ι (g : S ⟶ U.source.cover.obj n trivial)
    (h : ∀ z, ConnectedComponents.mk (U.map.app n trivial (g z)) =
      ConnectedComponents.mk (U.target.markedSimplex n t)) :
    U.liftNaive t g h ≫ (U.naiveOpen t n).ι = g :=
  IsOpenImmersion.lift_fac _ _ _

section Square

variable (V : RelativeHypercover x f) {m : ℕ}
  (g : U.source.cover.obj n trivial ⟶ V.source.cover.obj m trivial)
  (k : U.target.cover.obj n trivial ⟶ V.target.cover.obj m trivial)
  (e : g ≫ V.map.app m trivial = U.map.app n trivial ≫ k)
  (w : U.target.markedSimplex n ≫ k = V.target.markedSimplex m)

/-- Restriction of a map of levels above a marked map of targets. -/
def naiveSquare : (U.naiveOpen t n : Scheme.{u}) ⟶ (V.naiveOpen t m : Scheme.{u}) :=
  V.liftNaive t ((U.naiveOpen t n).ι ≫ g) fun z => by
    have h := congrArg (schemeComponents.map k) ((U.mem_naiveOpen_iff t n).mp z.property)
    rw [Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply g, e, ← w]
    exact h

@[reassoc]
theorem naiveSquare_ι :
    U.naiveSquare t V g k e w ≫ (V.naiveOpen t m).ι = (U.naiveOpen t n).ι ≫ g :=
  liftNaive_ι _ _ _ _

end Square

/-- The simplicial operator between selected opens. -/
def naiveOperator {m : ℕ} (d : ⦋m⦌ ⟶ ⦋n⦌) :
    (U.naiveOpen t n : Scheme.{u}) ⟶ (U.naiveOpen t m : Scheme.{u}) :=
  U.naiveSquare t U (U.source.cover.map d trivial trivial) (U.target.cover.map d trivial trivial)
    (U.map.naturality d trivial trivial) (U.target.markedSimplex_map d)

@[reassoc]
theorem naiveOperator_ι {m : ℕ} (d : ⦋m⦌ ⟶ ⦋n⦌) :
    U.naiveOperator t d ≫ (U.naiveOpen t m).ι =
      (U.naiveOpen t n).ι ≫ U.source.cover.map d trivial trivial :=
  naiveSquare_ι _ _ _ _ _ _ _

/-- The étale simplicial scheme whose components give the naive fiber. -/
def naiveDiagram : EtaleDiagram X allDegrees where
  obj n _ := U.naiveOpen t n
  π n _ := (U.naiveOpen t n).ι ≫ U.source.cover.π n trivial
  etale n _ := inferInstance
  map d _ _ := U.naiveOperator t d
  map_π d _ _ := by rw [naiveOperator_ι_assoc, EtaleDiagram.map_π]
  map_id n _ := by
    apply (cancel_mono (U.naiveOpen t n).ι).mp
    rw [naiveOperator_ι, EtaleDiagram.map_id, Category.comp_id, Category.id_comp]
  map_comp {k m n} c d _ _ _ := by
    apply (cancel_mono (U.naiveOpen t k).ι).mp
    rw [naiveOperator_ι, Category.assoc, naiveOperator_ι, naiveOperator_ι_assoc,
      EtaleDiagram.map_comp _ c d trivial trivial trivial]

/-- Inclusion of the selected simplices in the whole source. -/
def naiveInclusion : (U.naiveDiagram t).Hom U.source.cover.toEtaleDiagram (𝟙 X) where
  app n _ := (U.naiveOpen t n).ι
  w _ _ := (Category.comp_id _).symm
  naturality d _ _ := U.naiveOperator_ι t d

end EtaleHomotopy.RelativeHypercover
