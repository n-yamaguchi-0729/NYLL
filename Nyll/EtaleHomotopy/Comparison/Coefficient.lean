/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Continuous
public import Nyll.EtaleHomotopy.Pro.Cohomology.Evaluation

/-!
# Change of constant coefficients

Cochains depend covariantly on the coefficient group. We extend these
maps to continuous cohomology and characterize them on representatives
of classes at each stage of a pro-simplicial set.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe w t u

namespace EtaleHomotopy

section Simplicial

variable {A : Type*} [Category* A] [HasProducts.{u} A] [Preadditive A]

/-- Simplicial cochains as a functor of the coefficient group. -/
def simplicialCochainsFunctor : A ⥤ SSet.{u}ᵒᵖ ⥤ CochainComplex A ℕ where
  obj := simplicialCochains
  map f := Functor.whiskerRight (NatTrans.op ((SSet.chainComplexFunctor.{u} Aᵒᵖ).map f.op))
    (HomologicalComplex.unopFunctor A (ComplexShape.down ℕ))
  map_id M := by
    erw [op_id, (SSet.chainComplexFunctor.{u} Aᵒᵖ).map_id]
    rfl
  map_comp f g := by
    erw [op_comp, (SSet.chainComplexFunctor.{u} Aᵒᵖ).map_comp]
    rfl

/-- A change of coefficients acts by applying the group homomorphism
to the value on each simplex. -/
@[reassoc]
theorem simplicialCochainsMap_eval {M N : A} (f : M ⟶ N)
    (K : SSet.{u}) {n : ℕ} (x : K _⦋n⦌) :
    ((simplicialCochainsFunctor.map f).app (op K)).f n ≫ cochainEval N K x =
      cochainEval M K x ≫ f :=
  congrArg Quiver.Hom.unop (Sigma.ι_map
    (f := fun _ : K _⦋n⦌ ↦ op M) (g := fun _ ↦ op N) (fun _ ↦ f.op) x)

variable [CategoryWithHomology A]

/-- Simplicial cohomology as a functor of the coefficient group. -/
def simplicialCohomologyFunctor (n : ℕ) : A ⥤ SSet.{u}ᵒᵖ ⥤ A :=
  simplicialCochainsFunctor ⋙ (Functor.whiskeringRight _ _ _).obj
    (HomologicalComplex.homologyFunctor _ _ n)

end Simplicial

namespace ProSSet

/-- The functor of continuous cohomology with varying abelian coefficient group. -/
def continuousCohomologyFunctor (n : ℕ) :
    Ab.{u} ⥤ (Pro.{w, t} SSet.{u})ᵒᵖ ⥤ Ab.{max w t u} :=
  simplicialCohomologyFunctor n ⋙
    (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.uliftFunctor.{max w t} ⋙
    Pro.extendFunctor _ _

theorem continuousCohomologyFunctor_obj (M : Ab.{u}) (n : ℕ) :
    (continuousCohomologyFunctor.{w, t} n).obj M = continuousCohomology M n := rfl

/-- Change of coefficients commutes with the colimit structure maps. -/
@[reassoc]
theorem cohomologyι_coefficients {M N : Ab.{u}} (f : M ⟶ N)
    (n : ℕ) (X : Pro.{w, t} SSet.{u}) (i : X.I) :
    cohomologyι M n X i ≫ ((continuousCohomologyFunctor n).map f).app (op X) =
      AddCommGrpCat.uliftFunctor.map (((simplicialCohomologyFunctor n).map f).app
        (op (X.diagram.obj i))) ≫ cohomologyι N n X i :=
  Pro.extendι_extendNatTrans (Functor.whiskerRight ((simplicialCohomologyFunctor n).map f)
    AddCommGrpCat.uliftFunctor.{max w t}) X i

end ProSSet

end EtaleHomotopy
