/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.PointedHomotopy
public import Nyll.EtaleHomotopy.Hypercover.PathSections
public import Nyll.EtaleHomotopy.Hypercover.SimplicialEqualizer

/-!
# Products and constant paths of pointed hypercovers

Products carry the pair of marked lifts. For the homotopy equalizer
we use the constant path on the marked vertex, viewed as a section of
the path object of the zeroth row.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.PointedHypercover

variable {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}} {x : T ⟶ X _⦋0⦌}
  (U V : PointedHypercover x)

/-- The point on the product lies above the prescribed point in each factor. -/
def product : PointedHypercover x where
  cover := U.cover.product V.cover
  lift := pullback.lift U.lift V.lift (U.over.trans V.over.symm)
  over := (pullback.lift_fst_assoc _ _ _ _).trans U.over

/-- First map from the pointed product. -/
def fst : U.product V ⟶ U :=
  ⟨⟨U.cover.fst V.cover⟩, pullback.lift_fst _ _ _⟩

/-- Second map from the pointed product. -/
def snd : U.product V ⟶ V :=
  ⟨⟨U.cover.snd V.cover⟩, pullback.lift_snd _ _ _⟩

/-- The zeroth row of the pointed hypercover. -/
abbrev rowZero := U.cover.row (op ⦋0⦌)

/-- The marked lift as a vertex in the simplicial set of sections. -/
def markedSection : U.rowZero.sections x _⦋0⦌ := ⟨U.lift, U.over⟩

/-- The constant path on the chosen lift. -/
def constantPath : T ⟶ U.rowZero.path.obj 0 trivial :=
  U.rowZero.pathLift x (n := 0) (SSet.const U.markedSection)

/-- Both endpoints recover the chosen lift. -/
theorem constantPath_endpoint (e : Fin 2) :
    U.constantPath ≫ (U.rowZero.endpoint e).app 0 trivial = U.lift :=
  U.rowZero.pathLift_endpoint x (SSet.const U.markedSection) e U.markedSection (by
    rw [SSet.yonedaEquiv_symm_zero]
    exact SSet.comp_const _ _)

/-- Evaluation of this path is constant on every interval simplex. -/
theorem constantPath_eval (n : ℕ) (a : ⦋n⦌ ⟶ ⦋1⦌) :
    U.constantPath ≫ U.rowZero.path.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) trivial trivial ≫
      U.rowZero.pathEval n a = U.markedSimplex n :=
  U.rowZero.pathLift_eval x (SSet.const U.markedSection) (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) a

variable {U V}

/-- A pair of pointed maps sends the lift to the endpoints of the constant path. -/
theorem constantPath_pair (φ ψ : U ⟶ V) :
    U.lift ≫ (Hypercover.pair V.rowZero V.rowZero (φ.val.down.app (op ⦋0⦌))
      (ψ.val.down.app (op ⦋0⦌))).app 0 trivial =
      V.constantPath ≫ V.rowZero.pathEndpoints.app 0 trivial := by
  apply (EtaleDiagram.isPullback_fiber V.rowZero.toBase V.rowZero.toBase 0 trivial).hom_ext
  · erw [Category.assoc, Category.assoc, Hypercover.pair_fst, Hypercover.pathEndpoints,
      Hypercover.pair_fst]
    exact φ.property.trans (V.constantPath_endpoint 0).symm
  · erw [Category.assoc, Category.assoc, Hypercover.pair_snd, Hypercover.pathEndpoints,
      Hypercover.pair_snd]
    exact ψ.property.trans (V.constantPath_endpoint 1).symm

end EtaleHomotopy.PointedHypercover
