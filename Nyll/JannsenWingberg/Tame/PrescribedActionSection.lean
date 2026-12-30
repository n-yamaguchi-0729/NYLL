/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Tame.GeneralTameSection
public import Nyll.JannsenWingberg.FiniteAlgebra.PrescribedActionLift
public import Nyll.ProCGroups.ProC.Subgroups.Closed
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.ProCGroup
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-! # A tame section with a prescribed finite action -/

public section

namespace JannsenWingberg.TamePresentation

open ProCGroups ProCGroups.ProC

variable {G U V : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [Group U] [TopologicalSpace U] [T2Space U] [Group V]

/-- The prescribed-action equalizer still surjects onto the same marked tame
quotient, and its pro-p kernel gives a section with exactly that action. -/
theorem exists_section_with_prescribed_action
    (p q : ℕ) [Fact p.Prime] (hpq : p ∣ q)
    (π : G →ₜ* Carrier q) (hπ : Function.Surjective π)
    (hP : HasPGroupOpenNormalBasis p π.toMonoidHom.ker)
    (c : G →ₜ* U) (r : U →* V) (β : Carrier q →ₜ* U)
    (hReduction : ∀ g, r (c g) = r (β (π g)))
    (hImage : π.toMonoidHom.ker.map c.toMonoidHom = r.ker) :
    ∃ s : Carrier q →ₜ* G,
      π.comp s = ContinuousMonoidHom.id (Carrier q) ∧ c.comp s = β := by
  let E := c.toMonoidHom.eqLocus (β.comp π).toMonoidHom
  have hClosed : IsClosed (E : Set G) :=
    isClosed_eq c.continuous_toFun (β.comp π).continuous_toFun
  let f : E →ₜ* Carrier q :=
    ⟨π.toMonoidHom.comp E.subtype, π.continuous_toFun.comp continuous_subtypeVal⟩
  have hf : Function.Surjective f := by
    intro t
    obtain ⟨g, hg, hc⟩ := FiniteAlgebra.exists_lift_prescribed_value
      π.toMonoidHom hπ c.toMonoidHom r β hReduction hImage t
    have hmem : g ∈ E := hc.trans (congrArg β hg.symm)
    exact ⟨⟨g, hmem⟩, hg⟩
  let H : Subgroup π.toMonoidHom.ker := E.comap π.toMonoidHom.ker.subtype
  have hH : IsClosed (H : Set π.toMonoidHom.ker) :=
    hClosed.preimage continuous_subtypeVal
  have hProH := HasOpenNormalBasisInClass.of_isClosed_subgroup
    (FiniteGroupClass.pGroup_formation p).isomClosed
    (FiniteGroupClass.pGroup_subgroupClosed p) hP H hH
  let j : H →* f.toMonoidHom.ker :=
    { toFun := fun x => ⟨⟨x.val.val, x.property⟩, x.val.property⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hj : Continuous j :=
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _).subtype_mk _
  have hbij : Function.Bijective j := by
    constructor
    · intro x y h
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun z : f.toMonoidHom.ker => z.val.val) h
    · intro x
      exact ⟨⟨⟨x.val.val, x.property⟩, x.val.property⟩, rfl⟩
  have : CompactSpace E := isCompact_iff_compactSpace.mp hClosed.isCompact
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  have hProF : HasPGroupOpenNormalBasis p f.toMonoidHom.ker :=
    HasOpenNormalBasisInClass.ofContinuousMulEquiv hProH
      (ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2 j hj hbij)
  obtain ⟨sE, hsE⟩ := exists_section_of_proP_kernel_of_dvd p q hpq f hf hProF
  let s := (ProCGroups.ContinuousMonoidHom.subtype E).comp sE
  refine ⟨s, ?_, ?_⟩
  · change f.comp sE = ContinuousMonoidHom.id (Carrier q)
    exact hsE
  · apply ContinuousMonoidHom.ext
    intro t
    have ht : c (sE t).val = β (π (sE t).val) := (sE t).property
    have hπt : π (sE t).val = t := DFunLike.congr_fun hsE t
    exact ht.trans (congrArg β hπt)

end JannsenWingberg.TamePresentation
