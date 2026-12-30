/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.Topology.Separation.Hausdorff
import Nyll.ProCGroups.ProC.OpenNormalSubgroups.BasisAtOne
import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
import Nyll.ProCGroups.Topologies.QuotientMaps

/-! # Finite p-kernel lifts through profinite groups -/

public section

namespace JannsenWingberg

open ProCGroups ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup
  (quotientProj quotientProj_eq_one_iff quotientProj_surjective)

universe v w

/-- A group that lifts continuous maps through finite discrete extensions with p-group kernel
also lifts through profinite extensions with finite p-group kernel. The original extension is
the pullback of one quotient that separates its kernel. -/
theorem exists_profinite_lift_of_finite_pGroup_lifts {G : Type*} [Group G] [TopologicalSpace G]
    (p : ℕ)
    (hG : ∀ {A : Type v} {B : Type w} [Group A] [Group B] [TopologicalSpace A] [TopologicalSpace B]
      [Finite A] [Finite B] [DiscreteTopology A] [DiscreteTopology B]
      (f : A →ₜ* B), Function.Surjective f → IsPGroup p f.toMonoidHom.ker →
      ∀ g : G →ₜ* B, ∃ s : G →ₜ* A, f.comp s = g)
    {E : Type v} {H : Type w} [Group E] [Group H] [TopologicalSpace E] [TopologicalSpace H]
    [IsTopologicalGroup E] [IsTopologicalGroup H]
    [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] [T2Space H]
    (f : E →ₜ* H) (hf : Function.Surjective f) [Finite f.toMonoidHom.ker]
    (hP : IsPGroup p f.toMonoidHom.ker) (g : G →ₜ* H) :
    ∃ s : G →ₜ* E, f.comp s = g := by
  let A : Set E := (f.toMonoidHom.ker : Set E) \ {1}
  have hA : A.Finite := (Set.toFinite (f.toMonoidHom.ker : Set E)).subset Set.sdiff_subset
  have h1A : (1 : E) ∈ Aᶜ := fun h => h.2 rfl
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_sub_open_nhds_of_one
    hA.isClosed.isOpen_compl h1A
  have hsep {x : E} (hfₓ : f x = 1) (hUₓ : x ∈ (U : Subgroup E)) : x = 1 := by
    by_contra h
    exact hU hUₓ ⟨MonoidHom.mem_ker.mpr hfₓ, h⟩
  let J := OpenNormalSubgroup.map f
    (ProCGroups.ContinuousMonoidHom.isOpenMap_of_surjective_compact_t2 f hf) hf U
  let : CompactSpace H := hf.compactSpace f.continuous_toFun
  let fU : (E ⧸ (U : Subgroup E)) →ₜ* (H ⧸ (J : Subgroup H)) :=
    ProCGroups.QuotientGroup.mapContinuousMonoidHom f (fun x hx => ⟨x, hx, rfl⟩)
  have hfU : Function.Surjective fU := by
    intro y
    obtain ⟨z, rfl⟩ := quotientProj_surjective J y
    obtain ⟨x, rfl⟩ := hf z
    exact ⟨quotientProj U x, rfl⟩
  let j : f.toMonoidHom.ker →* fU.toMonoidHom.ker :=
    (quotientProj U).toMonoidHom.comp f.toMonoidHom.ker.subtype |>.codRestrict
      fU.toMonoidHom.ker (fun x => MonoidHom.mem_ker.mpr (by
        change quotientProj J (f (x : E)) = 1
        rw [show f (x : E) = 1 from MonoidHom.mem_ker.mp x.property, map_one]))
  have hj : Function.Surjective j := by
    intro y
    obtain ⟨x, hx⟩ := quotientProj_surjective U y.val
    have hy : quotientProj J (f x) = 1 := (congrArg fU hx).trans (MonoidHom.mem_ker.mp y.property)
    obtain ⟨u, hu, hux⟩ := quotientProj_eq_one_iff.mp hy
    have hk : x * u⁻¹ ∈ f.toMonoidHom.ker := by
      apply MonoidHom.mem_ker.mpr
      change f (x * u⁻¹) = 1
      rw [map_mul, map_inv, show f u = f x from hux, mul_inv_cancel]
    refine ⟨⟨x * u⁻¹, hk⟩, Subtype.ext ?_⟩
    change quotientProj U (x * u⁻¹) = y.val
    rw [map_mul, map_inv, quotientProj_eq_one_iff.mpr hu, inv_one, mul_one, hx]
  obtain ⟨sU, hsU⟩ := hG fU hfU (hP.of_surjective j hj) ((quotientProj J).comp g)
  let a := f.prod (quotientProj U)
  let R := a.toMonoidHom.range
  let aR := a.toMonoidHom.rangeRestrict
  have haR : Continuous aR :=
    a.continuous_toFun.subtype_mk (fun x => ⟨x, rfl⟩)
  have hbij : Function.Bijective aR := by
    refine ⟨?_, MonoidHom.rangeRestrict_surjective _⟩
    apply (MonoidHom.ker_eq_bot_iff aR).mp
    apply le_antisymm ?_ bot_le
    intro x hx
    have he := MonoidHom.mem_ker.mp hx
    exact Subgroup.mem_bot.mpr (hsep (congrArg (fun y : R => y.val.1) he)
      (quotientProj_eq_one_iff.mp (congrArg (fun y : R => y.val.2) he)))
  let e : E ≃ₜ* R := ContinuousMulEquiv.ofBijectiveCompactToT2 aR haR hbij
  have hpair (x : G) : (g x, sU x) ∈ R := by
    obtain ⟨y, hy⟩ := quotientProj_surjective U (sU x)
    have hd : quotientProj J (f y) = quotientProj J (g x) :=
      (congrArg fU hy).trans (DFunLike.congr_fun hsU x)
    have hz : f y * (g x)⁻¹ ∈ (J : Subgroup H) := by
      apply quotientProj_eq_one_iff.mp
      rw [map_mul, map_inv, hd, mul_inv_cancel]
    obtain ⟨u, hu, hfu⟩ := hz
    refine ⟨u⁻¹ * y, Prod.ext ?_ ?_⟩
    · change f (u⁻¹ * y) = g x
      rw [map_mul, map_inv, show f u = f y * (g x)⁻¹ from hfu, mul_inv_rev,
        inv_inv, inv_mul_cancel_right]
    · change quotientProj U (u⁻¹ * y) = sU x
      rw [map_mul, map_inv, quotientProj_eq_one_iff.mpr hu, inv_one, one_mul, hy]
  let m : G →ₜ* R :=
    ⟨(g.prod sU).toMonoidHom.codRestrict R hpair, (g.prod sU).continuous_toFun.subtype_mk hpair⟩
  let s : G →ₜ* E := (ContinuousMonoidHom.ofClass e.symm).comp m
  refine ⟨s, ?_⟩
  ext x
  exact congrArg (fun z : R => z.val.1) (e.apply_symm_apply (m x))

end JannsenWingberg
