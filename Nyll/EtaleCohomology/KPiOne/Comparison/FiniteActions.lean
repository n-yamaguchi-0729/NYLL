/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.ContinuousCohomology.CoinducedEffacement
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GroupCohomology.AddCommGrpModuleBridge
public import StacksFrontier.CategoryTheory.Sites.LocallyConstant.AbelianFiniteGModules

/-!
# Finite discrete modules for continuous cohomology

The finite objects form an abelian full subcategory of the discrete
continuous ℤ-modules, and the inclusion is exact. Forgetting the
ℤ-module structure identifies these objects with the finite abelian
groups with continuous action used by the geometric fibre equivalence.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Stacks.ContinuousCohomology Stacks.GroupCohomology

open scoped ZeroObject

universe u

namespace AlgebraicGeometry.EtaleKPiOne

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- The finiteness condition on discrete continuous ℤ-modules. -/
def finiteAction : ObjectProperty (ContinuousGModule.{u, u} G) :=
  fun M ↦ Finite M.obj.obj.V

instance : (finiteAction G).ContainsZero where
  exists_zero := by
    let U := Stacks.Injectives.continuousModuleUnderlying.{0, u, u} ℤ G
    have : U.Additive := additive_continuousModuleToModuleCat ℤ G
    have : Subsingleton (U.obj 0) :=
      ModuleCat.isZero_iff_subsingleton.mp (U.map_isZero (isZero_zero _))
    exact ⟨0, isZero_zero _, show Finite (U.obj 0) by infer_instance⟩

instance : (finiteAction G).IsClosedUnderSubobjects where
  prop_of_mono f _ h := by
    have : Finite _ := h
    exact Finite.of_injective _
      ((Stacks.ContinuousCohomology.mono_iff_injective.{0, u, 0} ℤ f).mp inferInstance)

instance : (finiteAction G).IsClosedUnderQuotients where
  prop_of_epi f _ h := by
    have : Finite _ := h
    exact Finite.of_surjective _
      ((Stacks.ContinuousCohomology.epi_iff_surjective.{0, u, 0} ℤ f).mp inferInstance)

instance : (finiteAction G).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := by
    have := preservesFiniteLimits_continuousModuleToModuleCat.{0, u, u} ℤ G
    change (isFiniteType.inverseImage
      (Stacks.Injectives.continuousModuleUnderlying.{0, u, u} ℤ G ⋙
        forget (ModuleCat.{u} ℤ))).IsClosedUnderLimitsOfShape (Discrete J)
    let := Fintype.ofFinite J
    infer_instance

/-- The inclusion of finite discrete modules is left exact. -/
instance : PreservesFiniteLimits (finiteAction G).ι :=
  have {X Y : (finiteAction G).FullSubcategory} (f : X ⟶ Y) :=
    (finiteAction G).preservesKernels_ι f
  (finiteAction G).ι.preservesFiniteLimits_of_preservesKernels

/-- The inclusion of finite discrete modules is right exact. -/
instance : PreservesFiniteColimits (finiteAction G).ι :=
  have {X Y : (finiteAction G).FullSubcategory} (f : X ⟶ Y) :=
    (finiteAction G).preservesCokernels_ι f
  (finiteAction G).ι.preservesFiniteColimits_of_preservesCokernels

/-- Forgetting the ℤ-module structure on finite continuous actions. -/
def finiteActionEquiv :
    (finiteAction G).FullSubcategory ≌ (ContinuousGAddCommGrp.isFinite.{u, u} G).FullSubcategory :=
  (continuousGModuleEquivContinuousGAddCommGrp G).congrFullSubcategory rfl

end AlgebraicGeometry.EtaleKPiOne
