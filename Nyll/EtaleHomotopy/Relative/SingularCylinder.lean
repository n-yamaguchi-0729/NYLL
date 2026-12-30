/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Relative.SingularEvaluation
public import Nyll.EtaleHomotopy.Relative.PointedHomotopy
public import Nyll.EtaleHomotopy.Pro.Completion.SharpUnit

/-!
# Extending homotopies across the singular realization unit

A cylinder with target a singular set canonically extends across the
unit on the source. Since this operation preserves the original cylinder
strictly along the unit, it respects pointed homotopies and their
compatibility with maps from unreplaced sources.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy

namespace Prism

variable {X : SSet.{u}} {Y : TopCat.{u}} (K : X ⊗ Δ[1] ⟶ TopCat.toSSet.obj Y)

/-- Extend a simplicial family through the topological path space. -/
def extendCylinder : TopCat.toSSet.obj (SSet.toTop.obj X) ⊗ Δ[1] ⟶ TopCat.toSSet.obj Y :=
  TopCat.toSSet.map ((sSetTopAdj.homEquiv X _).symm (paths K)) ▷ Δ[1] ≫ singularEvaluation Y

/-- This extension agrees strictly with the original cylinder on the unit. -/
theorem unit_extendCylinder : sSetTopAdj.unit.app X ▷ Δ[1] ≫ extendCylinder K = K := by
  rw [extendCylinder, ← Category.assoc, ← comp_whiskerRight]
  change sSetTopAdj.homEquiv X _ ((sSetTopAdj.homEquiv X _).symm (paths K)) ▷ Δ[1] ≫ _ = _
  rw [Equiv.apply_symm_apply, paths_evaluation]

/-- The initial endpoint is obtained by singularizing the lower adjoint. -/
theorem extendCylinder_zero :
    SSet.ι₀ ≫ extendCylinder K =
      TopCat.toSSet.map ((sSetTopAdj.homEquiv X Y).symm (SSet.ι₀ ≫ K)) := by
  rw [extendCylinder, SSet.ι₀_comp_assoc, singularEvaluation_zero, ← Functor.map_comp,
    ← sSetTopAdj.homEquiv_naturality_right_symm, paths_zero]

/-- The final endpoint is obtained by singularizing the upper adjoint. -/
theorem extendCylinder_one :
    SSet.ι₁ ≫ extendCylinder K =
      TopCat.toSSet.map ((sSetTopAdj.homEquiv X Y).symm (SSet.ι₁ ≫ K)) := by
  rw [extendCylinder, SSet.ι₁_comp_assoc, singularEvaluation_one, ← Functor.map_comp,
    ← sSetTopAdj.homEquiv_naturality_right_symm, paths_one]


variable {Z D : SSet.{u}} (L : X ⊗ Δ[1] ⟶ Z) {a : X ⟶ Z}

/-- Extension of a cylinder followed by the singular unit starts at the induced map. -/
theorem extendUnit_zero (h : SSet.ι₀ ≫ L = a) :
    SSet.ι₀ ≫ extendCylinder (L ≫ sSetTopAdj.unit.app Z) =
      TopCat.toSSet.map (SSet.toTop.map a) := by
  rw [extendCylinder_zero (Y := SSet.toTop.obj Z), ← Category.assoc, h,
    sSetTopAdj.homEquiv_naturality_left_symm, sSetTopAdj.homEquiv_symm_unit,
    Category.comp_id]

/-- Extension of a cylinder followed by the singular unit ends at the induced map. -/
theorem extendUnit_one (h : SSet.ι₁ ≫ L = a) :
    SSet.ι₁ ≫ extendCylinder (L ≫ sSetTopAdj.unit.app Z) =
      TopCat.toSSet.map (SSet.toTop.map a) := by
  rw [extendCylinder_one (Y := SSet.toTop.obj Z), ← Category.assoc, h,
    sSetTopAdj.homEquiv_naturality_left_symm, sSetTopAdj.homEquiv_symm_unit,
    Category.comp_id]

/-- Extension preserves a stationary subspace. -/
theorem extendUnit_rel {i : D ⟶ X} {j : D ⟶ Z} (h : i ▷ Δ[1] ≫ L = fst D _ ≫ j) :
    (i ≫ sSetTopAdj.unit.app X) ▷ Δ[1] ≫ extendCylinder (L ≫ sSetTopAdj.unit.app Z) =
      fst D _ ≫ j ≫ sSetTopAdj.unit.app Z := by
  rw [comp_whiskerRight, Category.assoc]
  exact (congrArg (fun k => i ▷ Δ[1] ≫ k) (unit_extendCylinder
    (Y := SSet.toTop.obj Z) (L ≫ sSetTopAdj.unit.app Z))).trans (by
      rw [← Category.assoc, h, Category.assoc])

end Prism

namespace PointedSSet.Homotopy

open Coskeleton

variable {X Y : PointedSSet.{u}} {f g : X ⟶ Y} (H : Homotopy f g)

/-- Apply singular realization to a pointed simplicial homotopy. -/
def singular : Homotopy (singularRealization.map f) (singularRealization.map g) where
  hom :=
    { h := Prism.extendCylinder (H.hom.h ≫ sSetTopAdj.unit.app Y.right)
      h₀ := Prism.extendUnit_zero H.hom.h (a := f.right) H.hom.h₀
      h₁ := Prism.extendUnit_one H.hom.h (a := g.right) H.hom.h₁
      rel := by
        refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ?_
        exact False.elim z.1.property }
  marked := Prism.extendUnit_rel H.hom.h (i := X.hom) (j := Y.hom) H.marked

/-- Compatibility of the extended pointed homotopy with the original one. -/
theorem singularUnit_singular :
    (singularUnit.app X).right ▷ Δ[1] ≫ H.singular.hom.h =
      H.hom.h ≫ (singularUnit.app Y).right :=
  Prism.unit_extendCylinder (Y := SSet.toTop.obj Y.right) (H.hom.h ≫ sSetTopAdj.unit.app Y.right)

end PointedSSet.Homotopy

end EtaleHomotopy
