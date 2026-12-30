/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Functor.EpiMono
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FiniteTypeExtension

/-!
# Finite type passes to actual epimorphic quotients

The original local generating covers are retained. Restriction to a slice
is a left adjoint, so the actual restricted morphisms are epimorphisms;
their images of the original finite generators generate the quotient.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory Limits

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C]
  {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{u}]
  [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- An epimorphic quotient of a finite-type sheaf of modules is finite type. -/
theorem isFiniteType_of_epi {M N : SheafOfModules.{u} R}
    (f : M ⟶ N) [Epi f] [M.IsFiniteType] : N.IsFiniteType := by
  have : ∀ X : C, PreservesColimitsOfSize.{u, u} (overFunctor.{u} R X) := fun X =>
    (overPushforwardOverAdj (R := R) X).leftAdjoint_preservesColimits
  exact Stacks.SheafOfModules.isFiniteType_of_epi f inferInstance

end SheafOfModules
