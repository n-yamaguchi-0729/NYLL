/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.StandardClasses
public import Nyll.ProCGroups.ProC.MaximalQuotients.ResidualPrimeExclusion
public import Nyll.ProCGroups.ProC.MaximalQuotients.UniversalProperty
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.ProCGroup
public import Nyll.ProCGroups.ProC.Subgroups.Closed
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-! # Prime-to-p residual cores and closed subgroup intersections -/

public section

namespace JannsenWingberg

open ProCGroups ProCGroups.ProC

universe u

/-- If the ambient prime-to-p residual core is pro-p, the residual core of
any closed subgroup is its literal intersection with that ambient core.
The subgroup is not required to be normal or to contain the ambient core. -/
theorem primeToResidualCore_map_subtype_eq_inf
    (p : ℕ) [Fact p.Prime]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
    (H : Subgroup G) (hH : IsClosed (H : Set G))
    (hP : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p)
      (proCResidualCore (FiniteGroupClass.sigmaGroup ({p}ᶜ)) G)) :
    (proCResidualCore (FiniteGroupClass.sigmaGroup ({p}ᶜ)) H).map H.subtype =
      proCResidualCore (FiniteGroupClass.sigmaGroup ({p}ᶜ)) G ⊓ H := by
  have : CompactSpace H := hH.isClosedEmbedding_subtypeVal.compactSpace
  have hmap := map_proCResidualCore_le_of_hom
    (FiniteGroupClass.sigmaGroup_fullFormation ({p}ᶜ)).hereditary
    H.subtype continuous_subtypeVal
  let P : Subgroup G := proCResidualCore (FiniteGroupClass.sigmaGroup ({p}ᶜ)) G
  let R : Subgroup H := P.comap H.subtype
  let S : Subgroup P := H.comap P.subtype
  have hSclosed : IsClosed (S : Set P) := hH.preimage continuous_subtypeVal
  have hS : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) S :=
    HasOpenNormalBasisInClass.of_isClosed_subgroup
      (FiniteGroupClass.pGroup_formation p).isomClosed
      (FiniteGroupClass.pGroup_subgroupClosed p) hP S hSclosed
  let e : S ≃ₜ* R :=
    { toMulEquiv :=
        { toFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
          invFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      continuous_toFun :=
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk
          (fun x : S => x.property)).subtype_mk (fun x : S => x.val.property)
      continuous_invFun :=
        ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk
          (fun x : R => x.property)).subtype_mk (fun x : R => x.val.property) }
  have hR : HasOpenNormalBasisInClass (FiniteGroupClass.pGroup p) R :=
    HasOpenNormalBasisInClass.ofContinuousMulEquiv hS e
  have hRcore : R ≤ proCResidualCore (FiniteGroupClass.sigmaGroup ({p}ᶜ)) H :=
    subgroup_le_sigmaResidualCore_of_proP (sigma := ({p}ᶜ)) p
      (fun hp => hp (Set.mem_singleton p)) R hR
  apply le_antisymm
  · intro x hx
    refine ⟨hmap hx, ?_⟩
    rcases hx with ⟨y, _, rfl⟩
    exact y.property
  · intro x hx
    refine ⟨⟨x, hx.2⟩, ?_, rfl⟩
    exact hRcore (show (⟨x, hx.2⟩ : H) ∈ R from hx.1)

end JannsenWingberg
