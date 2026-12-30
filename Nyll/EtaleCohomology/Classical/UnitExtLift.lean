/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ExtAlgebraComparison
public import Nyll.EtaleCohomology.Sites.ModuleUniverse
public import Nyll.EtaleCohomology.Sites.AbelianUniverse

/-!
# Yoneda products of the constant rank-one étale sheaf in two universes

The underlying abelian sheaf of a lifted injective need only be acyclic
for global sections. This follows from NYLL's injective acyclicity and the
small étale coefficient-lift theorem.
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian
open Stacks.EtaleCohomology Stacks.Cohomology.GlobalSections
open EtaleCohomology.Sites

namespace EtaleCohomology.Classical

open scoped EtaleCohomology.Sites.AbelianUniverse

variable (X : Scheme.{u}) (Λ : Type) [CommRing Λ]

/-- The constant rank-one module in the original coefficient universe. -/
abbrev liftedUnitSheaf :=
  (constantSheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} Λ))).obj
    (ModuleCat.of (ULift.{u} Λ) (ULift.{u} Λ))

/-- The coefficient lift of an injective is acyclic for Ext from the unit. -/
theorem acyclic_lifted_injective
    (I : Sheaf X.smallEtaleTopology (ModuleCat.{u} (ULift.{u} Λ))) [Injective I] (n : ℕ) :
    Subsingleton (Ext.{u + 1} (constantModuleSheaf Λ X.smallEtaleTopology)
      ((moduleSheafLift X Λ).obj I) (n + 1)) := by
  let e := extForgetSheafHAddEquiv Λ X ((moduleSheafLift X Λ).obj I) (n + 1)
  let F := (forgetCoefficients.{u + 1, u, u, u} (J := X.smallEtaleTopology)
    (R := ULift.{u} Λ)).obj I
  have hv : Subsingleton (Sheaf.H.{u, u} F (n + 1)) :=
    etaleInjectiveModule_cohomology_subsingleton X (ULift.{u} Λ) I n
  have hl := (subsingleton_smallEtaleSheafH_ulift_iff X F (n + 1)).mpr hv
  let H := Sheaf.H.{u + 1, u + 1} ((sheafCompose X.smallEtaleTopology
    AddCommGrpCat.uliftFunctor.{u + 1, u}).obj F) (n + 1)
  exact ⟨fun a b => e.injective (show (e a : H) = (e b : H) from hl.elim _ _)⟩

/-- Lifting the coefficient universe induces an isomorphism in every degree. -/
def unitExtLift (i : ℕ) :
    Ext.{u} (liftedUnitSheaf X Λ) (liftedUnitSheaf X Λ) i ≃+
      Ext.{u + 1} (constantModuleSheaf Λ X.smallEtaleTopology : EtaleModules.{u, 0} Λ X)
        (constantModuleSheaf Λ X.smallEtaleTopology) i :=
  selfExtAddEquiv (moduleSheafLift X Λ) (moduleSheafLiftUnitIso X Λ)
    (acyclic_lifted_injective X Λ) i

/-- Lifting the coefficient universe commutes with Yoneda products. -/
theorem unitExtLift_comp {a b c : ℕ} (h : a + b = c)
    (x : Ext.{u} (liftedUnitSheaf X Λ) (liftedUnitSheaf X Λ) a)
    (y : Ext.{u} (liftedUnitSheaf X Λ) (liftedUnitSheaf X Λ) b) :
    unitExtLift X Λ c (x.comp y h) = (unitExtLift X Λ a x).comp (unitExtLift X Λ b y) h :=
  selfExtAddEquiv_comp (moduleSheafLift X Λ) (moduleSheafLiftUnitIso X Λ)
    (acyclic_lifted_injective X Λ) x y h

end EtaleCohomology.Classical
