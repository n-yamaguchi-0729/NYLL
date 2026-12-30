/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Site.DerivedSections
public import StacksFrontier.CategoryTheory.Sites.GlobalSections.ModuleCohomologyComparison

/-!
# The universal δ-functor of sheaf cohomology

Cohomology of abelian sheaves is Ext from the constant integer sheaf.
The corresponding δ-functor is universal on any of the sites with
enough injectives used for étale cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy

open CategoryTheory.Abelian

namespace Resolution

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]

/-- Cohomology of abelian sheaves on an étale site, with its Ext δ-functor. -/
def sheafDelta : DeltaFunctor (Sheaf J Ab.{u + 1}) Ab.{u + 1} :=
  ModuleSheafCohomology.extDeltaFunctor (𝟭 (Sheaf J Ab.{u + 1}))
    ((constantSheaf J Ab.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)))

/-- This is exactly sheaf cohomology as defined via Ext. -/
theorem sheafDelta_functor (n : ℕ) : (sheafDelta J).functor n = H J n := rfl

/-- The connecting morphism is the usual one of sheaf cohomology. -/
theorem sheafDelta_δ {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact) (n : ℕ) :
    (sheafDelta J).δ hS n = AddCommGrpCat.ofHom (Sheaf.H.δ hS n (n + 1) rfl) := rfl

instance [EnoughInjectives (Sheaf J Ab.{u + 1})] : (sheafDelta J).IsUniversal :=
  DeltaFunctor.isUniversal_of_isZero_injective (sheafDelta J) (by
    intro n I _
    exact AddCommGrpCat.isZero_of_subsingleton (AddCommGrpCat.of (I.H.{u + 1} (n + 1))))

end Resolution

end EtaleHomotopy
