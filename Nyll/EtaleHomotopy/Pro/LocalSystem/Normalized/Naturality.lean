/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.Complex

/-!
# Functoriality of normalized local cochains

Every cosimplicial map, in particular pullback followed by a change of
coefficients, commutes with the comparison in cohomology.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicTopology HomologicalComplex
open Stacks.GroupCohomology.TrivialBar
open scoped Simplicial

universe u

namespace EtaleHomotopy.LocalSystem

variable {X Y Z : SSet.{u}} {L : LocalSystem X Ab.{u}} {M : LocalSystem Y Ab.{u}}
  {N : LocalSystem Z Ab.{u}} (a : L.cosimplicial ⟶ M.cosimplicial)

/-- The map on normalized complexes induced by a cosimplicial map. -/
def normalizedCochainsMap : L.normalizedCochains ⟶ M.normalizedCochains where
  f n := AddCommGrpCat.ofHom
    (((a.app ⦋n⦌).hom.comp (L.normalizedGroup n).subtype).codRestrict
      (M.normalizedGroup n) fun v ↦ map_mem_normalizedGroup a v.property)
  comm' i j _ := ConcreteCategory.hom_ext _ _ fun v ↦ Subtype.ext
    (ConcreteCategory.congr_hom (((alternatingCofaceMapComplex _).map a).comm i j) v.val)

theorem normalizedCochainsMap_id :
    normalizedCochainsMap (𝟙 L.cosimplicial) = 𝟙 _ := rfl

theorem normalizedCochainsMap_comp (b : M.cosimplicial ⟶ N.cosimplicial) :
    normalizedCochainsMap (a ≫ b) = normalizedCochainsMap a ≫ normalizedCochainsMap b := rfl

@[reassoc]
theorem normalizedCochainsMap_include :
    normalizedCochainsMap a ≫ M.includeNormalized =
      L.includeNormalized ≫ (alternatingCofaceMapComplex _).map a := rfl

@[reassoc]
theorem normalizeCochains_map :
    L.normalizeCochains ≫ normalizedCochainsMap a =
      (alternatingCofaceMapComplex _).map a ≫ M.normalizeCochains := by
  apply HomologicalComplex.Hom.ext
  funext n
  exact ConcreteCategory.hom_ext _ _ fun v ↦
    Subtype.ext (ConcreteCategory.congr_hom (cosimplicialPInftyApp_naturality a n) v)

/-- The normalized comparison is natural for simplicial pullback and
coefficient changes. -/
@[reassoc]
theorem normalizedCohomologyIso_naturality (n : ℕ) :
    homologyMap (normalizedCochainsMap a) n ≫ (M.normalizedCohomologyIso n).hom =
      (L.normalizedCohomologyIso n).hom ≫
        homologyMap ((alternatingCofaceMapComplex _).map a) n :=
  ((homologyMap_comp (normalizedCochainsMap a) M.includeNormalized n).symm.trans
    (congrArg (fun g ↦ homologyMap g n) (normalizedCochainsMap_include a))).trans
      (homologyMap_comp _ _ _)

end EtaleHomotopy.LocalSystem
