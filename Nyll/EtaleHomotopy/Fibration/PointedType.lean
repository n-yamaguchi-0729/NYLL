/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Fibration.PointedInitial
public import Nyll.EtaleHomotopy.Pro.Completion.PointedHomotopy
public import Nyll.EtaleHomotopy.Components.Homotopy

/-!
# The pro-homotopy type indexed by pointed hypercovers

The diagonal homotopy is constant on the entire marked interval,
by naturality in the horizontal direction. Pointed localization thus
descends to the category of homotopy classes of pointed hypercovers.
This is the source of the comparison in Friedlander, Proposition 6.3.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy

variable {X : SimplicialObject Scheme.{u}} {T : Scheme.{u}} {x : T ⟶ X _⦋0⦌}

namespace PointedHypercover

variable {U V : PointedHypercover x} {φ ψ : U ⟶ V}

/-- Degenerate the marked point first vertically and then horizontally. -/
theorem diagonal_marked (U : PointedHypercover x) (n : ℕ) :
    U.lift ≫ U.cover.diagonal.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op =
      U.markedSimplex n ≫
        (U.cover.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op).app n trivial := by
  let b := SimplexCategory.const ⦋n⦌ ⦋0⦌ 0
  exact (congrArg (U.lift ≫ ·) ((U.cover.map b.op).naturality b trivial trivial).symm).trans
    (Category.assoc _ _ _).symm

/-- A relative vertical homotopy is constant on the marked lift on the diagonal. -/
theorem marked_homotopy (H : SimplicialHypercover.Homotopy φ.val.down ψ.val.down)
    (h : ∀ (n : ℕ) (a : ⦋n⦌ ⟶ ⦋1⦌),
      U.markedSimplex n ≫ (H.app (op ⦋0⦌)).app n a = V.markedSimplex n)
    (n : ℕ) (a : ⦋n⦌ ⟶ ⦋1⦌) :
    (U.lift ≫ U.cover.diagonal.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op) ≫
      (H.app (op ⦋n⦌)).app n a =
        V.lift ≫ V.cover.diagonal.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op := by
  rw [diagonal_marked, diagonal_marked]
  let b := (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op
  exact (Category.assoc _ _ _).trans ((congrArg (U.markedSimplex n ≫ ·)
    (H.naturality b n a)).trans ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (V.cover.map b).app n trivial) (h n a))))

/-- Relative homotopies are identified by pointed localization. -/
theorem map_eq_of_homotopy (t : T) (h : homotopyRel x φ ψ) :
    pointedHomotopyType.map (stageMap t φ) = pointedHomotopyType.map (stageMap t ψ) := by
  obtain ⟨H, hh⟩ := h
  apply pointedHomotopyType_map_eq_of_homotopy H.components
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  exact congrArg (fun f : T ⟶ V.cover.diagonal.obj n ↦ ConnectedComponents.mk (f t))
    (marked_homotopy (φ := φ) (ψ := ψ) H hh n.unop.len (SSet.stdSimplex.objEquiv p.2))

end PointedHypercover

namespace PointedHR

variable (x) (t : T)

/-- Pointed homotopy types of the diagonal components of all pointed hypercovers. -/
def diagram : PointedHR x ⥤ HoPointedSSet.{u} :=
  CategoryTheory.Quotient.lift _ (PointedHypercover.stages x t ⋙ pointedHomotopyType)
    (fun _ _ _ _ ↦ PointedHypercover.map_eq_of_homotopy t)

/-- The pointed pro-homotopy type indexed by homotopy classes of pointed hypercovers. -/
def proType : Pro.{u + 1, u + 1} HoPointedSSet.{u} := Pro.of (diagram x t)

end PointedHR

end EtaleHomotopy
