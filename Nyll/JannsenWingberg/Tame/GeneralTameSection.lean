/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Tame.TameSection
public import Nyll.JannsenWingberg.Tame.FiniteComplements
public import Nyll.JannsenWingberg.Tame.TameInertia
public import Nyll.ProCGroups.ProC.InverseLimits.Predicates
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.ProCGroup
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Nyll.ProCGroups.Topologies.QuotientMaps
public import Mathlib.Data.Nat.GCD.Basic

/-! # Tame splitting at a general residue-field cardinality -/

public section

namespace JannsenWingberg.TamePresentation

open ProCGroups ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup
  (quotientProj quotientProj_eq_one_iff quotientProj_surjective)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- A tame marking with pro-p kernel splits whenever p divides its residue
cardinality. The same marked generators and projection are retained. In
particular this applies to q=p^f for every positive residue degree f. -/
theorem exists_section_of_proP_kernel_of_dvd
    (p q : ℕ) [Fact p.Prime] (hpq : p ∣ q) (π : G →ₜ* Carrier q)
    (hπ : Function.Surjective π) (hP : HasPGroupOpenNormalBasis p π.toMonoidHom.ker) :
    ∃ s : Carrier q →ₜ* G, π.comp s = ContinuousMonoidHom.id (Carrier q) := by
  apply exists_section_of_finite_relations q π
  intro U
  let J := ProC.OpenNormalSubgroup.map π
    (ProCGroups.ContinuousMonoidHom.isOpenMap_of_surjective_compact_t2 π hπ) hπ U
  let f : (G ⧸ (U : Subgroup G)) →ₜ* (Carrier q ⧸ (J : Subgroup (Carrier q))) :=
    QuotientGroup.mapContinuousMonoidHom π (fun x hx => ⟨x, hx, rfl⟩)
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨y, rfl⟩ := quotientProj_surjective J z
    obtain ⟨x, rfl⟩ := hπ y
    exact ⟨quotientProj U x, rfl⟩
  let g : π.toMonoidHom.ker →ₜ* f.toMonoidHom.ker :=
    { toFun := fun x => ⟨quotientProj U x.val, MonoidHom.mem_ker.mpr (by
          change quotientProj J (π x.val) = 1
          rw [show π x.val = 1 from MonoidHom.mem_ker.mp x.property, map_one])⟩
      map_one' := Subtype.ext (map_one (quotientProj U))
      map_mul' := fun x y => Subtype.ext (map_mul (quotientProj U) x.val y.val)
      continuous_toFun :=
        ((quotientProj U).continuous_toFun.comp continuous_subtypeVal).subtype_mk _ }
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨x, hx⟩ := quotientProj_surjective U z.val
    have hz : quotientProj J (π x) = 1 :=
      (congrArg f hx).trans (MonoidHom.mem_ker.mp z.property)
    obtain ⟨u, hu, hux⟩ := quotientProj_eq_one_iff.mp hz
    have hk : x * u⁻¹ ∈ π.toMonoidHom.ker := MonoidHom.mem_ker.mpr (by
      change π (x * u⁻¹) = 1
      rw [map_mul, map_inv, show π u = π x from hux, mul_inv_cancel])
    refine ⟨⟨x * u⁻¹, hk⟩, Subtype.ext ?_⟩
    change quotientProj U (x * u⁻¹) = z.val
    rw [map_mul, map_inv, quotientProj_eq_one_iff.mpr hu, inv_one, mul_one, hx]
  let : DiscreteTopology f.toMonoidHom.ker :=
    inferInstanceAs (DiscreteTopology (Subtype (· ∈ f.toMonoidHom.ker)))
  have hPfin : IsPGroup p f.toMonoidHom.ker := by
    let V := ProC.OpenNormalSubgroup.ker g
    have hV := HasOpenNormalBasisInClass.quotient_mem (FiniteGroupClass.pGroup_formation p) hP V
    exact hV.2.of_equiv (QuotientGroup.quotientKerEquivOfSurjective g.toMonoidHom hg)
  let I := (inertiaSubgroup q).map (quotientProj J).toMonoidHom
  let : I.Normal := Subgroup.Normal.map inferInstance (quotientProj J).toMonoidHom
    (quotientProj_surjective J)
  have hI : I = Subgroup.zpowers (quotientProj J (tau q)) :=
    map_inertiaSubgroup_eq_zpowers q (quotientProj J)
  have hIp : p.Coprime (Nat.card I) := by
    rw [hI, Nat.card_zpowers]
    exact Nat.Coprime.of_dvd_left hpq
      (orderOf_map_coprime_of_tame_relation (quotientProj J).toMonoidHom (relation q)).symm
  have ht : quotientProj J (tau q) ∈ I := ⟨tau q, tau_mem_inertiaSubgroup q, rfl⟩
  have hr : quotientProj J (sigma q) * quotientProj J (tau q) * (quotientProj J (sigma q))⁻¹ =
      quotientProj J (tau q) ^ q := by
    simpa only [map_mul, map_inv, map_pow] using congrArg (quotientProj J) (relation q)
  obtain ⟨a, b, ha, hb, hab⟩ := exists_finite_tame_markedLift f.toMonoidHom hf hPfin I hIp ht hr
  have lift_mark (y : G ⧸ (U : Subgroup G)) (t : Carrier q) (hy : f y = quotientProj J t) :
      ∃ x : G, π x = t ∧ quotientProj U x = y := by
    obtain ⟨x, hx⟩ := quotientProj_surjective U y
    have hd : quotientProj J (π x) = quotientProj J t := (congrArg f hx).trans hy
    have hxd : π x * t⁻¹ ∈ (J : Subgroup (Carrier q)) := by
      apply quotientProj_eq_one_iff.mp
      rw [map_mul, map_inv, hd, mul_inv_cancel]
    obtain ⟨u, hu, hπu⟩ := hxd
    refine ⟨u⁻¹ * x, ?_, ?_⟩
    · rw [map_mul, map_inv, show π u = π x * t⁻¹ from hπu, mul_inv_rev,
        inv_inv, inv_mul_cancel_right]
    · rw [map_mul, map_inv, quotientProj_eq_one_iff.mpr hu, inv_one, one_mul, hx]
  obtain ⟨a', ha', haq⟩ := lift_mark a (sigma q) ha
  obtain ⟨b', hb', hbq⟩ := lift_mark b (tau q) hb
  refine ⟨a', b', ha', hb', quotientProj_eq_one_iff.mp ?_⟩
  calc
    quotientProj U (relator q a' b') =
        relator q (quotientProj U a') (quotientProj U b') :=
      map_relator (quotientProj U).toMonoidHom q a' b'
    _ = 1 := by rw [haq, hbq]; exact (relator_eq_one_iff q a b).mpr hab


end JannsenWingberg.TamePresentation
