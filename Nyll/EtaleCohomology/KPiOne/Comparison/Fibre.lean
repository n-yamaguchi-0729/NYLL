/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.KPiOne.Comparison.GroupCohomology
public import Nyll.EtaleCohomology.KPiOne.Comparison.Monodromy

/-!
# The geometric stalk as a discrete module

The Galois category description of the fundamental group uses abelian
groups with continuous action. Continuous cohomology uses discrete
ℤ-modules. The two descriptions of the geometric fibre agree.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry Opposite
open Stacks.EtaleCohomology Stacks.ConstantSheaf

universe u

namespace AlgebraicGeometry.EtaleKPiOne

open Stacks.GroupCohomology

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Reading the discrete module back as an abelian group with action
recovers the original action, naturally in the coefficients. -/
def discreteModuleIso {A : Type*} [Category* A]
    (e : A ≌ (ContinuousGAddCommGrp.isFinite.{u, u} G).FullSubcategory) :
    discreteModule e ⋙ (continuousGModuleEquivContinuousGAddCommGrp G).functor ≅
      e.functor ⋙ ObjectProperty.ι _ :=
  Functor.isoWhiskerLeft e.functor
    (Functor.isoWhiskerRight (finiteActionEquiv G).counitIso (ObjectProperty.ι _))

variable {X : Scheme.{u}} [ConnectedSpace X] (x : GeometricPoint X)

/-- The finite discrete `π₁(X,x)`-module `F_x` of a finite locally constant abelian sheaf. -/
abbrev fibre : Coeff X ⥤ ContinuousGModule.{u + 1, u + 1} (EtaleFundamentalGroup X x) :=
  discreteModule (monodromy x)

/-- As an abelian group the coefficient module is the stalk at `x`. -/
def stalkIsoFibre :
    let B := BigEtaleSite.containing X
    let S : B.Scheme := ⟨X, BigEtaleSite.contains_containing X⟩
    (boundedEquiv B S).functor ⋙ ObjectProperty.ι _ ⋙
        abelianEtaleStalkFunctor.{u, u + 1} B X S.property x ≅
      fibre x ⋙ Stacks.Injectives.continuousModuleUnderlying ℤ (EtaleFundamentalGroup X x) ⋙
        forget₂ (ModuleCat ℤ) AddCommGrpCat :=
  stalkIsoMonodromy x ≪≫ Functor.isoWhiskerRight
    (discreteModuleIso (monodromy x)).symm (ContinuousGAddCommGrp.forget _)

/-- The category of local systems here has finite stalks. -/
theorem finite_fibre (F : Coeff X) : Finite ((fibre x).obj F).obj.obj.V :=
  ((actionEquiv (monodromy x)).functor.obj F).property

end AlgebraicGeometry.EtaleKPiOne
