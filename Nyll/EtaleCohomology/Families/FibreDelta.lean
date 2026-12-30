/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.Sections
public import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparison

/-!
# Pullback on fibre cohomology as a morphism of δ-functors

For a map of the fibre to itself and an identification of the
coefficients, the pullbacks on the ordinary Ext groups respect both
coefficient maps and connecting homomorphisms. The functor variable
here is the sheaf on the original total space.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme Stacks.EtaleCohomology
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

variable {X T : Scheme.{u}} (p : T ⟶ X)

/-- The cohomology of the fibre, as a δ-functor of the original coefficients. -/
abbrev fibreDelta :=
  ModuleSheafCohomology.extDeltaFunctor.{u + 1} (smallEtalePullbackAb p) (sectionSource T)

variable (f : T ⟶ T) (a : smallEtalePullbackAb p ⋙ smallEtalePullbackAb f ⟶
    smallEtalePullbackAb p)

/-- The map in a single degree, natural in the sheaf on the total space. -/
def fibreDeltaMap (n : ℕ) : (fibreDelta p).functor n ⟶ (fibreDelta p).functor n where
  app F := AddCommGrpCat.ofHom (etaleCohomologyPullback f (a.app F) n)
  naturality F G q := by
    ext x
    change Sheaf.H.{u + 1} ((smallEtalePullbackAb p).obj F) n at x
    change etaleCohomologyPullback f (a.app G) n
        (x.comp (Ext.mk₀ ((smallEtalePullbackAb p).map q)) (add_zero n)) =
      (etaleCohomologyPullback f (a.app F) n x).comp
        (Ext.mk₀ ((smallEtalePullbackAb p).map q)) (add_zero n)
    rw [etaleCohomologyPullback_mk₀_comp, etaleCohomologyPullback_comp_mk₀]
    exact congrArg (fun v => etaleCohomologyPullback f v n x) (a.naturality q)

/-- Pullback respects boundaries, giving a morphism in all degrees. -/
def fibreDeltaAction : fibreDelta p ⟶ fibreDelta p where
  app := fibreDeltaMap p f a
  comm {S} hS n := by
    ext x
    have h := hS.map_of_exact (smallEtalePullbackAb p)
    exact etaleCohomologyPullback_comp_extClass f h h (a.app S.X₁) (a.app S.X₂) (a.app S.X₃)
      (a.naturality S.f) (a.naturality S.g) n x

end EtaleCohomology.Families
