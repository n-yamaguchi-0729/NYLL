/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.FiniteYoneda

/-!
# From the cup product to composition of self-extensions

Transport the product for a commutative coefficient ring through the
change of universe before specializing to the prime-power levels.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections

namespace EtaleCohomology.Classical

variable (X : Scheme.{u})

-- Cancel the inverse comparison before expanding either cup product.
private theorem comparison_apply {A B C : Type*} [Add A] [Add B] [Add C]
    (e : A ≃+ B) (t : A ≃+ C) (x : A) :
    e.symm.trans t (e x) = t x :=
  congrArg t (e.symm_apply_apply x)

/-- For any small commutative coefficient ring the change of universe
identifies cup product with Yoneda composition. -/
theorem unitCohomologyYonedaEquiv_cup (Λ : Type) [CommRing Λ]
    {a b c : ℕ} (h : a + b = c)
    (x : etaleCohomology X (ULift.{u} Λ) (liftedUnitSheaf X Λ) a)
    (y : etaleCohomology X (ULift.{u} Λ) (liftedUnitSheaf X Λ) b) :
    unitCohomologyYonedaEquiv X Λ c
      (etaleCohomologyCup X (ULift.{u} Λ) (liftedUnitSheaf X Λ) a b c h x y) =
      (unitCohomologyYonedaEquiv X Λ a x).comp (unitCohomologyYonedaEquiv X Λ b y) h := by
  rw [etaleCohomologyCup_apply]
  let e := fun i => etaleConstantModuleExtCohomologyEquiv X (ULift.{u} Λ)
    (liftedUnitSheaf X Λ) i
  let u := (e a).symm x
  let v := (e b).symm y
  exact (comparison_apply (e c).toAddEquiv (unitExtLift X Λ c) (u.comp v h)).trans
    (unitExtLift_comp X Λ h u v)

end EtaleCohomology.Classical
