/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Tame.GeneralTameSection
import Nyll.ProCGroups.ProC.InverseLimits.FiniteQuotients
import Nyll.ProCGroups.ProC.OpenNormalSubgroups.ProCGroup
import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-! # Lifting tame maps through pro-p extensions -/

public section

namespace JannsenWingberg.TamePresentation

open ProCGroups ProCGroups.ProC

/-- A continuous map from the tame group of residue cardinality q lifts through
a surjection with pro-p kernel whenever p divides q. -/
theorem exists_lift_of_proP_kernel_of_dvd (p q : ℕ) [Fact p.Prime] (hpq : p ∣ q)
    {E H : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    [Group H] [TopologicalSpace H] [T2Space H]
    (f : E →ₜ* H) (hf : Function.Surjective f)
    (hP : HasPGroupOpenNormalBasis p f.toMonoidHom.ker) (g : Carrier q →ₜ* H) :
    ∃ s : Carrier q →ₜ* E, f.comp s = g := by
  let S := (g.toMonoidHom.comp (MonoidHom.fst (Carrier q) E)).eqLocus
    (f.toMonoidHom.comp (MonoidHom.snd (Carrier q) E))
  have hS : IsClosed (S : Set (Carrier q × E)) :=
    isClosed_eq (g.continuous_toFun.comp continuous_fst)
      (f.continuous_toFun.comp continuous_snd)
  let : CompactSpace S := isCompact_iff_compactSpace.mp hS.isCompact
  let r : S →ₜ* Carrier q :=
    ⟨(MonoidHom.fst (Carrier q) E).comp S.subtype, continuous_fst.comp continuous_subtypeVal⟩
  let v : S →ₜ* E :=
    ⟨(MonoidHom.snd (Carrier q) E).comp S.subtype, continuous_snd.comp continuous_subtypeVal⟩
  have hr : Function.Surjective r := by
    intro t
    obtain ⟨x, hx⟩ := hf (g t)
    exact ⟨⟨(t, x), hx.symm⟩, rfl⟩
  let j : f.toMonoidHom.ker →* r.toMonoidHom.ker :=
    { toFun := fun x => ⟨⟨(1, (x : E)), by
          change g 1 = f (x : E)
          rw [map_one, show f (x : E) = 1 from MonoidHom.mem_ker.mp x.property]⟩, rfl⟩
      map_one' := rfl
      map_mul' := fun _ _ => Subtype.ext (Subtype.ext (Prod.ext (one_mul _).symm rfl)) }
  have hj : Continuous j :=
    ((continuous_const.prodMk continuous_subtypeVal).subtype_mk _).subtype_mk _
  have hbij : Function.Bijective j := by
    constructor
    · intro x y h
      exact Subtype.ext (congrArg (fun z : r.toMonoidHom.ker => z.val.val.2) h)
    · intro z
      have hz : g z.val.val.1 = f z.val.val.2 := z.val.property
      have ht : z.val.val.1 = 1 := z.property
      have hx : f z.val.val.2 = 1 := by rw [← hz, ht, map_one]
      exact ⟨⟨z.val.val.2, MonoidHom.mem_ker.mpr hx⟩,
        Subtype.ext (Subtype.ext (Prod.ext ht.symm rfl))⟩
  let : CompactSpace f.toMonoidHom.ker :=
    isCompact_iff_compactSpace.mp (ContinuousMonoidHom.isClosed_ker f).isCompact
  have hPr : HasPGroupOpenNormalBasis p r.toMonoidHom.ker :=
    HasOpenNormalBasisInClass.ofContinuousMulEquiv hP
      (ContinuousMulEquiv.ofBijectiveCompactToT2 j hj hbij)
  obtain ⟨s, hs⟩ := exists_section_of_proP_kernel_of_dvd p q hpq r hr hPr
  refine ⟨v.comp s, ?_⟩
  ext t
  have ht : r (s t) = t :=
    congrArg (fun φ : Carrier q →ₜ* Carrier q => φ t) hs
  exact (show g (r (s t)) = f (v (s t)) from (s t).property).symm.trans (congrArg g ht)

/-- A continuous map from the tame group lifts through a surjection with pro-`p` kernel. -/
theorem exists_lift_of_proP_kernel (p : ℕ) [Fact p.Prime]
    {E H : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
    [Group H] [TopologicalSpace H] [T2Space H]
    (f : E →ₜ* H) (hf : Function.Surjective f)
    (hP : HasPGroupOpenNormalBasis p f.toMonoidHom.ker) (g : Carrier p →ₜ* H) :
    ∃ s : Carrier p →ₜ* E, f.comp s = g :=
  exists_lift_of_proP_kernel_of_dvd p p dvd_rfl f hf hP g

/-- Finite tame lifting for the original residue cardinality q, including
q=p^f for every positive f. The specified tame map is retained. -/
theorem exists_lift_of_finite_pGroup_kernel_of_dvd (p q : ℕ) [Fact p.Prime] (hpq : p ∣ q)
    {E H : Type*} [Group E] [TopologicalSpace E] [Finite E] [DiscreteTopology E]
    [Group H] [TopologicalSpace H] [T2Space H]
    (f : E →ₜ* H) (hf : Function.Surjective f)
    (hP : IsPGroup p f.toMonoidHom.ker) (g : Carrier q →ₜ* H) :
    ∃ s : Carrier q →ₜ* E, f.comp s = g :=
  exists_lift_of_proP_kernel_of_dvd p q hpq f hf
    (HasOpenNormalBasisInClass.of_finite_discrete
      (FiniteGroupClass.pGroup_formation p).quotientClosed ⟨inferInstance, hP⟩) g

/-- A continuous map from the tame group lifts through a finite discrete extension
with p-group kernel. -/
theorem exists_lift_of_finite_pGroup_kernel (p : ℕ) [Fact p.Prime]
    {E H : Type*} [Group E] [TopologicalSpace E] [Finite E] [DiscreteTopology E]
    [Group H] [TopologicalSpace H] [T2Space H]
    (f : E →ₜ* H) (hf : Function.Surjective f)
    (hP : IsPGroup p f.toMonoidHom.ker) (g : Carrier p →ₜ* H) :
    ∃ s : Carrier p →ₜ* E, f.comp s = g :=
  exists_lift_of_finite_pGroup_kernel_of_dvd p p dvd_rfl f hf hP g

end JannsenWingberg.TamePresentation
