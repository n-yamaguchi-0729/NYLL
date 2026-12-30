/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.NaiveDiagram

/-!
# Maps and homotopies of the naive diagrams

The selected simplices are stable under maps of relative hypercovers
and under every simplex of a pointed homotopy. This permits the use of
cohomology of the diagrams on the relative homotopy category.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace EtaleHomotopy.RelativeHypercover

variable {X Y T : Scheme.{u}} {x : T ⟶ X} {f : X ⟶ Y} [IsLocallyNoetherian Y]
  (t : T) {U V W : RelativeHypercover x f} (a : U ⟶ V)

/-- A relative refinement acts on the naive diagram. -/
def naiveMap : (U.naiveDiagram t).Hom (V.naiveDiagram t) (𝟙 X) where
  app n _ := U.naiveSquare t V (a.source.map.down.app n trivial)
    (a.target.map.down.app n trivial) (a.square.w n trivial)
    (SpecialHypercover.map_markedSimplex a.target n)
  w n _ := by
    change _ ≫ (V.naiveOpen t n).ι ≫ V.source.cover.π n trivial =
      ((U.naiveOpen t n).ι ≫ U.source.cover.π n trivial) ≫ 𝟙 X
    rw [naiveSquare_ι_assoc, EtaleDiagram.Hom.w, Category.assoc]
  naturality {m n} d _ _ := by
    dsimp only [naiveDiagram]
    apply (cancel_mono (V.naiveOpen t m).ι).mp
    rw [Category.assoc, naiveSquare_ι, naiveOperator_ι_assoc, Category.assoc,
      naiveOperator_ι, naiveSquare_ι_assoc, EtaleDiagram.Hom.naturality]

@[reassoc]
theorem naiveMap_ι (n : ℕ) :
    (naiveMap t a).app n trivial ≫ (V.naiveOpen t n).ι =
      (U.naiveOpen t n).ι ≫ a.source.map.down.app n trivial :=
  naiveSquare_ι t U V (a.source.map.down.app n trivial) (a.target.map.down.app n trivial)
    (a.square.w n trivial) (SpecialHypercover.map_markedSimplex a.target n)

theorem naiveMap_id (U : RelativeHypercover x f) (n : ℕ) :
    (naiveMap t (𝟙 U)).app n trivial = 𝟙 _ := by
  apply (cancel_mono (U.naiveOpen t n).ι).mp
  exact (naiveMap_ι t (𝟙 U) n).trans ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem naiveMap_comp (b : V ⟶ W) (n : ℕ) :
    (naiveMap t (a ≫ b)).app n trivial =
      (naiveMap t a).app n trivial ≫ (naiveMap t b).app n trivial := by
  apply (cancel_mono (W.naiveOpen t n).ι).mp
  refine (naiveMap_ι t (a ≫ b) n).trans (Eq.symm ?_)
  exact (Category.assoc _ _ _).trans
    ((congrArg ((naiveMap t a).app n trivial ≫ ·) (naiveMap_ι t b n)).trans
      (naiveMap_ι_assoc t a n (b.source.map.down.app n trivial)))

variable {a} {b : U ⟶ V}

/-- A homotopy of relative maps restricts to the naive diagrams. -/
def Homotopy.naive (H : Homotopy a b) :
    EtaleDiagram.Homotopy (naiveMap t a) (naiveMap t b) where
  app n d := U.naiveSquare t V (H.source.hom.app n d) (H.target.hom.app n d)
    (H.w n d) (H.target.marked n d)
  w n d := by
    change _ ≫ (V.naiveOpen t n).ι ≫ V.source.cover.π n trivial =
      ((U.naiveOpen t n).ι ≫ U.source.cover.π n trivial) ≫ 𝟙 X
    rw [naiveSquare_ι_assoc, EtaleDiagram.Homotopy.w, Category.assoc]
  naturality {m n} d e := by
    dsimp only [naiveDiagram]
    apply (cancel_mono (V.naiveOpen t m).ι).mp
    rw [Category.assoc, naiveSquare_ι, naiveOperator_ι_assoc, Category.assoc,
      naiveOperator_ι, naiveSquare_ι_assoc, EtaleDiagram.Homotopy.naturality]
  zero n := by
    apply (cancel_mono (V.naiveOpen t n).ι).mp
    refine Eq.trans ?_ (naiveMap_ι t a n).symm
    rw [naiveSquare_ι, EtaleDiagram.Homotopy.zero]
  one n := by
    apply (cancel_mono (V.naiveOpen t n).ι).mp
    refine Eq.trans ?_ (naiveMap_ι t b n).symm
    rw [naiveSquare_ι, EtaleDiagram.Homotopy.one]

end EtaleHomotopy.RelativeHypercover
