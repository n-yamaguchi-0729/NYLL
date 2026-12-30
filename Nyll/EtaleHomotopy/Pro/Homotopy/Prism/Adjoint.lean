/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.Prism.Naturality
public import Mathlib.Topology.Homotopy.TopCat.Basic

/-!
# Realizing a simplicial family of paths

By adjunction, the compatible geometric prisms give a map from the
realization into the path space of the target.
-/

@[expose] public section

open CategoryTheory Convexity MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace EtaleHomotopy.Prism

variable {X : SSet.{u}} {Y : TopCat.{u}}

variable (K : X ⊗ Δ[1] ⟶ TopCat.toSSet.obj Y)

/-- The simplicial map to the singular set of the path space defined
by the prism triangulations. -/
noncomputable def paths : X ⟶ TopCat.toSSet.obj (TopCat.of C(unitInterval, Y)) where
  app n := TypeCat.ofHom fun x ↦
    ((TopCat.of C(unitInterval, Y)).toSSetObjEquiv n).symm (realize K x).curry
  naturality {n m} a := by
    refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    apply ((TopCat.of C(unitInterval, Y)).toSSetObjEquiv m).injective
    refine ContinuousMap.ext fun s ↦ ContinuousMap.ext fun t ↦ ?_
    exact realize_naturality K x a.unop (s, t)

/-- Evaluation of a path at a fixed time. -/
noncomputable def evaluate (Y : TopCat.{u}) (t : unitInterval) :
    TopCat.of C(unitInterval, Y) ⟶ Y :=
  TopCat.ofHom ⟨fun p ↦ p t, continuous_eval_const t⟩

/-- Evaluating the path at zero recovers the lower face. -/
theorem paths_zero : paths K ≫ TopCat.toSSet.map (evaluate Y 0) = SSet.ι₀ ≫ K := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  apply (Y.toSSetObjEquiv n).injective
  exact ContinuousMap.ext (realize_zero K x)

/-- Evaluating the path at one recovers the upper face. -/
theorem paths_one : paths K ≫ TopCat.toSSet.map (evaluate Y 1) = SSet.ι₁ ≫ K := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  apply (Y.toSSetObjEquiv n).injective
  exact ContinuousMap.ext (realize_one K x)

/-- A simplicial cylinder into the singular set yields a homotopy of
the adjoint maps. -/
noncomputable def homotopy :
    TopCat.Homotopy ((sSetTopAdj.homEquiv X Y).symm (SSet.ι₀ ≫ K))
      ((sSetTopAdj.homEquiv X Y).symm (SSet.ι₁ ≫ K)) where
  toFun z := (sSetTopAdj.homEquiv X _).symm (paths K) z.2 z.1
  continuous_toFun := (((sSetTopAdj.homEquiv X _).symm (paths K)).hom.uncurry.continuous).comp
    continuous_swap
  map_zero_left x := by
    rw [← paths_zero, sSetTopAdj.homEquiv_naturality_right_symm]
    rfl
  map_one_left x := by
    rw [← paths_one, sSetTopAdj.homEquiv_naturality_right_symm]
    rfl

end EtaleHomotopy.Prism
