/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.PointedHypercover

/-!
# The pointed homotopy category of hypercovers

Pointed homotopies are vertical simplicial homotopies which restrict
to the constant homotopy on the marked lift. We take the categorical
quotient, and record its functor to the unpointed homotopy category.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}} (x : T ⟶ X _⦋0⦌)

namespace PointedHypercover

/-- The degenerate vertical simplex of the marked vertex in row zero. -/
def markedSimplex {x : T ⟶ X _⦋0⦌} (U : PointedHypercover x) (n : ℕ) :
    T ⟶ (U.cover.row (op ⦋0⦌)).obj n trivial :=
  U.lift ≫ (U.cover.row (op ⦋0⦌)).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) trivial trivial

/-- One step of homotopy relative to the chosen lift. -/
def homotopyRel : HomRel (PointedHypercover x) :=
  fun U V φ ψ ↦ ∃ H : SimplicialHypercover.Homotopy φ.val.down ψ.val.down,
    ∀ (n : ℕ) (a : ⦋n⦌ ⟶ ⦋1⦌),
      U.markedSimplex n ≫ (H.app (op ⦋0⦌)).app n a = V.markedSimplex n

end PointedHypercover

/-- The homotopy category of hypercovers pointed over `x`. -/
abbrev PointedHR := CategoryTheory.Quotient (PointedHypercover.homotopyRel x)

namespace PointedHR

/-- The projection from pointed morphisms to homotopy classes. -/
abbrev quotient : PointedHypercover x ⥤ PointedHR x :=
  CategoryTheory.Quotient.functor _

/-- Forgetting the point respects homotopy. -/
def forget : PointedHR x ⥤ SimplicialHR X :=
  CategoryTheory.Quotient.lift _
    (PointedHypercover.forget x ⋙ SimplicialHR.quotient X)
    (fun _ _ _ _ h ↦ SimplicialHR.map_eq_of_homotopy h.choose)

variable {x}

/-- Every morphism is represented by a map preserving the chosen lifts. -/
theorem exists_map {U V : PointedHR x} (f : U ⟶ V) :
    ∃ φ : U.as ⟶ V.as, (quotient x).map φ = f :=
  (quotient x).map_surjective (X := U.as) (Y := V.as) f

end PointedHR

end EtaleHomotopy
