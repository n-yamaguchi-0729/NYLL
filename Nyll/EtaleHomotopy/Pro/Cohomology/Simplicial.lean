/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
public import Mathlib.Algebra.Homology.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products

/-!
# Simplicial cohomology with constant coefficients

Take simplicial chains in the opposite category to obtain the usual
complex of products over the simplices, with the alternating face
differential. A simplicial homotopy induces a cochain homotopy.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe w t u v s

namespace EtaleHomotopy

variable {A : Type s} [Category.{v} A] [Preadditive A] [HasProducts.{u} A] (M : A)

/-- The simplicial cochain complex with coefficients in `M`. -/
noncomputable def simplicialCochains : SSet.{u}ᵒᵖ ⥤ CochainComplex A ℕ :=
  ((SSet.chainComplexFunctor Aᵒᵖ).obj (op M)).op ⋙
    HomologicalComplex.unopFunctor A (ComplexShape.down ℕ)

/-- A simplicial homotopy induces a cochain homotopy of the pullbacks. -/
noncomputable def simplicialCochainsHomotopy {X Y : SSet.{u}} {f g : X ⟶ Y}
    (H : SSet.Homotopy f g) :
    Homotopy ((simplicialCochains M).map f.op) ((simplicialCochains M).map g.op) :=
  (H.chainComplexMap (op M)).unop

variable [CategoryWithHomology A]

/-- Simplicial cohomology in degree `n` with constant coefficients in `M`. -/
noncomputable def simplicialCohomology (n : ℕ) : SSet.{u}ᵒᵖ ⥤ A :=
  simplicialCochains M ⋙ HomologicalComplex.homologyFunctor A (ComplexShape.up ℕ) n

/-- Homotopic maps induce the same pullback on simplicial cohomology. -/
theorem simplicialCohomology_map_eq_of_homotopy (n : ℕ) {X Y : SSet.{u}} {f g : X ⟶ Y}
    (H : SSet.Homotopy f g) :
    (simplicialCohomology M n).map f.op = (simplicialCohomology M n).map g.op :=
  (simplicialCochainsHomotopy M H).homologyMap_eq n

end EtaleHomotopy
