/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.ProC.InverseLimits.Predicates
public import Nyll.JannsenWingberg.Tame.FiniteComplements
public import Nyll.JannsenWingberg.Tame.TameInertia

/-! # Compactness for a section of the marked tame presentation -/

@[expose] public section

namespace JannsenWingberg.TamePresentation

open ProCGroups ProCGroups.ProC
open ProCGroups.ProC.OpenNormalSubgroup
  (quotientProj quotientProj_eq_one_iff quotientProj_surjective)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

/-- Lifts of the tame marking satisfying the relation modulo each open normal subgroup
give a continuous section. The pairs used at the finite stages may be chosen independently. -/
theorem exists_section_of_finite_relations (q : ℕ) (π : G →ₜ* Carrier q)
    (hfinite : ∀ U : OpenNormalSubgroup G, ∃ a b : G,
      π a = sigma q ∧ π b = tau q ∧ relator q a b ∈ (U : Subgroup G)) :
    ∃ s : Carrier q →ₜ* G, π.comp s = ContinuousMonoidHom.id (Carrier q) := by
  let S (U : OpenNormalSubgroup G) : Set (G × G) :=
    {x | π x.1 = sigma q ∧ π x.2 = tau q ∧ relator q x.1 x.2 ∈ (U : Subgroup G)}
  have hclosed (U : OpenNormalSubgroup G) : IsClosed (S U) := by
    have hrel : Continuous (fun x : G × G => relator q x.1 x.2) :=
      ((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul
        (continuous_snd.pow q).inv
    exact (isClosed_eq (π.continuous_toFun.comp continuous_fst) continuous_const).inter
      ((isClosed_eq (π.continuous_toFun.comp continuous_snd) continuous_const).inter
        (U.toOpenSubgroup.isClosed.preimage hrel))
  have hnonempty (U : OpenNormalSubgroup G) : (S U).Nonempty := by
    obtain ⟨a, b, ha, hb, hab⟩ := hfinite U
    exact ⟨(a, b), ha, hb, hab⟩
  have hdir : Directed (· ⊇ ·) S := by
    intro U V
    exact ⟨U ⊓ V, fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.1⟩,
      fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.2⟩⟩
  let : Nonempty (OpenNormalSubgroup G) := ⟨⊤⟩
  obtain ⟨⟨a, b⟩, hab⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S hdir hnonempty (fun U => (hclosed U).isCompact) hclosed
  have hmem (U : OpenNormalSubgroup G) : (a, b) ∈ S U := Set.mem_iInter.mp hab U
  have hr : relator q a b = 1 := by
    apply ProCGroups.ProC.OpenNormalSubgroup.eq_of_forall_quotientProj_eq
    intro U
    rw [map_one]
    exact ProCGroups.ProC.OpenNormalSubgroup.quotientProj_eq_one_iff.mpr (hmem U).2.2
  let s := lift q a b ((relator_eq_one_iff q a b).1 hr)
  refine ⟨s, hom_ext ?_ ?_⟩
  · change π (lift q a b _ (sigma q)) = sigma q
    rw [lift_sigma]
    exact (hmem ⊤).1
  · change π (lift q a b _ (tau q)) = tau q
    rw [lift_tau]
    exact (hmem ⊤).2.1

/-- A continuous tame marking with pro-`p` kernel splits. Finite tame conjugation relations
are lifted through the finite images of the kernel and made compatible by compactness. -/
theorem exists_section_of_proP_kernel (p : ℕ) [Fact p.Prime] (π : G →ₜ* Carrier p)
    (hπ : Function.Surjective π) (hP : HasPGroupOpenNormalBasis p π.toMonoidHom.ker) :
    ∃ s : Carrier p →ₜ* G, π.comp s = ContinuousMonoidHom.id (Carrier p) := by
  apply exists_section_of_finite_relations p π
  intro U
  let J := ProC.OpenNormalSubgroup.map π
    (ProCGroups.ContinuousMonoidHom.isOpenMap_of_surjective_compact_t2 π hπ) hπ U
  let f : (G ⧸ (U : Subgroup G)) →ₜ* (Carrier p ⧸ (J : Subgroup (Carrier p))) :=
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
  let I := (inertiaSubgroup p).map (quotientProj J).toMonoidHom
  let : I.Normal := Subgroup.Normal.map inferInstance (quotientProj J).toMonoidHom
    (quotientProj_surjective J)
  have hI : I = Subgroup.zpowers (quotientProj J (tau p)) :=
    map_inertiaSubgroup_eq_zpowers p (quotientProj J)
  have hIp : p.Coprime (Nat.card I) := by
    rw [hI, Nat.card_zpowers]
    exact (orderOf_map_coprime_of_tame_relation (quotientProj J).toMonoidHom (relation p)).symm
  have ht : quotientProj J (tau p) ∈ I := ⟨tau p, tau_mem_inertiaSubgroup p, rfl⟩
  have hr : quotientProj J (sigma p) * quotientProj J (tau p) * (quotientProj J (sigma p))⁻¹ =
      quotientProj J (tau p) ^ p := by
    simpa only [map_mul, map_inv, map_pow] using congrArg (quotientProj J) (relation p)
  obtain ⟨a, b, ha, hb, hab⟩ := exists_finite_tame_markedLift f.toMonoidHom hf hPfin I hIp ht hr
  have lift_mark (y : G ⧸ (U : Subgroup G)) (t : Carrier p) (hy : f y = quotientProj J t) :
      ∃ x : G, π x = t ∧ quotientProj U x = y := by
    obtain ⟨x, hx⟩ := quotientProj_surjective U y
    have hd : quotientProj J (π x) = quotientProj J t := (congrArg f hx).trans hy
    have hxd : π x * t⁻¹ ∈ (J : Subgroup (Carrier p)) := by
      apply quotientProj_eq_one_iff.mp
      rw [map_mul, map_inv, hd, mul_inv_cancel]
    obtain ⟨u, hu, hπu⟩ := hxd
    refine ⟨u⁻¹ * x, ?_, ?_⟩
    · rw [map_mul, map_inv, show π u = π x * t⁻¹ from hπu, mul_inv_rev,
        inv_inv, inv_mul_cancel_right]
    · rw [map_mul, map_inv, quotientProj_eq_one_iff.mpr hu, inv_one, one_mul, hx]
  obtain ⟨a', ha', haq⟩ := lift_mark a (sigma p) ha
  obtain ⟨b', hb', hbq⟩ := lift_mark b (tau p) hb
  refine ⟨a', b', ha', hb', quotientProj_eq_one_iff.mp ?_⟩
  calc
    quotientProj U (relator p a' b') =
        relator p (quotientProj U a') (quotientProj U b') :=
      map_relator (quotientProj U).toMonoidHom p a' b'
    _ = 1 := by rw [haq, hbq]; exact (relator_eq_one_iff p a b).mpr hab

end JannsenWingberg.TamePresentation

end
