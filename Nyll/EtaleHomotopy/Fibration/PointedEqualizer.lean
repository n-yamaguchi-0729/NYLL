/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.PointedPaths
public import Nyll.EtaleHomotopy.Hypercover.Cofiltered

/-!
# Cofilteredness of the pointed homotopy category

The marked point on a homotopy equalizer uses the constant path on
the common image of the two lifts. Its evaluation in every vertical
degree proves that the equalizing homotopy is relative to the lift.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}} {x : T ⟶ X _⦋0⦌}

namespace PointedHypercover

variable {U V : PointedHypercover x} (φ ψ : U ⟶ V)

/-- Lift the point to the homotopy equalizer by the constant path. -/
def homotopyEqualizer : PointedHypercover x where
  cover := SimplicialHypercover.homotopyEqualizer φ.val.down ψ.val.down
  lift := pullback.lift U.lift V.constantPath (constantPath_pair φ ψ)
  over := (pullback.lift_fst_assoc _ _ _ _).trans U.over

/-- Projection from the homotopy equalizer, preserving the lift. -/
def equalizerMap : homotopyEqualizer φ ψ ⟶ U :=
  ⟨⟨SimplicialHypercover.equalizerMap φ.val.down ψ.val.down⟩, pullback.lift_fst _ _ _⟩

/-- The path of the marked vertex is the constant path. -/
theorem equalizerPath_lift :
    (homotopyEqualizer φ ψ).lift ≫
      ((SimplicialHypercover.equalizerPath φ.val.down ψ.val.down).app (op ⦋0⦌)).app 0 trivial =
        V.constantPath :=
  pullback.lift_snd _ _ _

/-- Evaluation of a relative path on any marked simplex. -/
theorem pathEval_marked {E : PointedHypercover x}
    (p : E.rowZero.toEtaleDiagram.Hom V.rowZero.path (𝟙 _))
    (hp : E.lift ≫ p.app 0 trivial = V.constantPath) (n : ℕ) (a : ⦋n⦌ ⟶ ⦋1⦌) :
    E.markedSimplex n ≫ p.app n trivial ≫ V.rowZero.pathEval n a = V.markedSimplex n := by
  let b := SimplexCategory.const ⦋n⦌ ⦋0⦌ 0
  let m := V.rowZero.path.map b trivial trivial ≫ V.rowZero.pathEval n a
  have e := p.naturality_assoc b trivial trivial (V.rowZero.pathEval n a)
  calc
    _ = E.lift ≫ E.rowZero.map b trivial trivial ≫ p.app n trivial ≫ V.rowZero.pathEval n a :=
      Category.assoc _ _ _
    _ = E.lift ≫ p.app 0 trivial ≫ m := congrArg (E.lift ≫ ·) e
    _ = (E.lift ≫ p.app 0 trivial) ≫ m := (Category.assoc _ _ _).symm
    _ = V.constantPath ≫ m := congrArg (· ≫ m) hp
    _ = V.markedSimplex n := V.constantPath_eval n a

/-- The two composites are homotopic relative to the point. -/
theorem equalizer_homotopy :
    homotopyRel x (equalizerMap φ ψ ≫ φ) (equalizerMap φ ψ ≫ ψ) := by
  refine ⟨(SimplicialHypercover.equalizerHomotopy φ.val.down ψ.val.down).changeBase
    (Category.id_comp _), ?_⟩
  exact pathEval_marked (V := V) (E := homotopyEqualizer φ ψ)
    ((SimplicialHypercover.equalizerPath φ.val.down ψ.val.down).app (op ⦋0⦌))
    (equalizerPath_lift φ ψ)

end PointedHypercover

namespace PointedHR

/-- Pointed hypercovers up to homotopy relative to the chosen point are cofiltered. -/
instance (x : T ⟶ X _⦋0⦌) : IsCofiltered (PointedHR x) where
  nonempty := ⟨(quotient x).obj ⟨SimplicialHypercover.const X, x, Category.comp_id _⟩⟩
  cone_objs U V := ⟨(quotient x).obj (U.as.product V.as), (quotient x).map (U.as.fst V.as),
    (quotient x).map (U.as.snd V.as), trivial⟩
  cone_maps U V f g := by
    obtain ⟨φ, rfl⟩ := exists_map f
    obtain ⟨ψ, rfl⟩ := exists_map g
    refine ⟨(quotient x).obj (PointedHypercover.homotopyEqualizer φ ψ),
      (quotient x).map (PointedHypercover.equalizerMap φ ψ), ?_⟩
    rw [← (quotient x).map_comp, ← (quotient x).map_comp]
    exact CategoryTheory.Quotient.sound _ (PointedHypercover.equalizer_homotopy φ ψ)

end PointedHR

end EtaleHomotopy
