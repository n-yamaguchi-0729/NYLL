/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.ExtSupport
public import Nyll.EtaleCohomology.Duality.CompactSupport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.CompactlySupportedCohomologyUnboundedExactness

/-!
# Vanishing of products with complementary étale supports

The two restrictions are the actual inverse image functors. On the
open part the identification with restriction is needed only at the
end of the second extension.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open Stacks.EtaleCohomology EtaleCohomology.Classical

namespace EtaleCohomology.Duality

attribute [local instance] etaleModuleInverseImage_preservesFiniteLimits
  etaleModuleInverseImage_preservesFiniteColimits

/-- Yoneda composition vanishes for disjoint supports, in all degrees. -/
theorem ext_comp_eq_zero_of_openComplement (Λ : Type) [CommRing Λ]
    {X Y U : Scheme.{u}} (i : Y ⟶ X) [IsClosedImmersion i]
    (j : U ⟶ X) [IsOpenImmersion j] (hij : Set.range j.base = (Set.range i.base)ᶜ)
    {A B C : EtaleModules.{u, 0} Λ X} {a b c : ℕ} (h : a + b = c)
    (x : Ext.{u + 1} A B a) (y : Ext.{u + 1} B C b)
    (hx : x.mapExactFunctor (etaleModuleInverseImage.{u, 0} Λ i) = (0 : Ext.{u + 1} _ _ a))
    (hy : y.mapExactFunctor (etaleModuleInverseImage.{u, 0} Λ j) = (0 : Ext.{u + 1} _ _ b)) :
    x.comp y h = 0 := by
  have : PreservesFiniteLimits (etaleModuleDirectImage.{u, 0} Λ i) := by
    have := (etaleModuleInverseImageAdj.{u, 0} Λ i).rightAdjoint_preservesLimits.{0, 0}
    infer_instance
  obtain ⟨_, hs⟩ := shortExact_etaleModuleExtensionByZero_directImage Λ i j hij B
  exact comp_eq_zero_of_disjoint_support (etaleModuleInverseImageAdj.{u, 0} Λ i)
    (etaleModuleExtensionByZeroAdj.{u, 0} Λ j) hs x y h hx
    (mapExactFunctor_zero_of_natTrans (etaleModuleInverseImageRestrictionIso.{u, 0} Λ j).inv y hy)

end EtaleCohomology.Duality
