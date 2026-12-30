/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Families.StalkExtension
public import Nyll.EtaleCohomology.Families.Sections
public import StacksFrontier.CategoryTheory.Abelian.DeltaFunctor.MapExact

/-!
# Extension of an action on stalks

Evaluate all higher direct images by an exact functor, typically the
geometric stalk functor. Its natural endomorphisms then act by
morphisms of δ-functors.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open Stacks.EtaleCohomology
open scoped EtaleCohomology.Sites.AbelianUniverse

namespace EtaleCohomology.Families

attribute [local instance] HasDerivedCategory.standard

variable {X Y : Scheme.{u}} (g : X ⟶ Y)
    (S : Sheaf Y.smallEtaleTopology Ab.{u + 1} ⥤ Ab.{u + 1})
    [S.Additive] [PreservesFiniteLimits S] [PreservesFiniteColimits S]

/-- The stalks of the higher direct images as a δ-functor on the total space. -/
abbrev stalkDelta :=
  (Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives
    (smallEtalePushforwardAb g)).mapExact S

/-- The stalk δ-functor is universal, by vanishing on injectives. -/
theorem stalkDelta_isUniversal : (stalkDelta g S).IsUniversal := by
  apply DeltaFunctor.isUniversal_of_isZero_injective
  intro n I hI
  exact S.map_isZero (isZero_rightDerived_succ_of_injective g n I)

/-- A natural action on stalks acts on this δ-functor. -/
def stalkDeltaAction (a : S ⟶ S) : stalkDelta g S ⟶ stalkDelta g S where
  app n := Functor.whiskerLeft ((smallEtalePushforwardAb g).rightDerived n) a
  comm {_} h n := (a.naturality (directImageδ g h n)).symm

/-- The initial component is evaluation on the ordinary direct image. -/
def stalkDeltaZero : (stalkDelta g S).functor 0 ≅ smallEtalePushforwardAb g ⋙ S :=
  Functor.isoWhiskerRight (smallEtalePushforwardAb g).rightDerivedZeroIsoSelf S

/-- The initial comparison is equivariant. -/
theorem stalkDeltaZero_action (a : S ⟶ S) :
    (stalkDeltaAction g S a).app 0 ≫ (stalkDeltaZero g S).hom =
      (stalkDeltaZero g S).hom ≫ Functor.whiskerLeft (smallEtalePushforwardAb g) a := by
  apply NatTrans.ext
  exact funext fun F =>
    (a.naturality ((smallEtalePushforwardAb g).rightDerivedZeroIsoSelf.hom.app F)).symm

end EtaleCohomology.Families
