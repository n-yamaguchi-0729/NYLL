/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.CyclotomicInversion
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.Quotient
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.InertiaOrder
public import Nyll.EtaleFundamentalGroups.GaloisCategories.DiscreteCharacters
public import Nyll.ProCGroups.Abelian.CharacterDetection
public import Nyll.ProCGroups.Abelian.TopologicalAbelianizationKernel
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Topology.Homeomorph.Lemmas
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
public import Nyll.ProCGroups.Topologies.TopologicallyCharacteristicSubgroups

/-!
# Abelianized fundamental groups across an arithmetic boundary

Conjugacy to the inverse element and the odd order of each finite inertia group force abelian
characters to kill boundary inertia.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

open AlgebraicGeometry.CartierBoundary

namespace EtaleFundamentalGroups.CartierBoundary

universe u v

variable {X : Scheme.{u}} [ConnectedSpace X] [IsLocallyNoetherian X]

/-- A finite cover whose deck group embeds into an abelian group has trivial
boundary stabilizers under the arithmetic hypotheses. Cyclotomic inversion
makes each character value have order dividing two, while the inertia order bound gives
an odd order from the actual stabilizer subgroup. -/
private theorem isBoundaryUnramified_of_abelian_embedding
    (D : X.EffectiveCartierDivisor) (hhor : IsHorizontal D)
    (hreg : D.IsAmbientRegularAlongSupport)
    (hnc : D.HasNormalCrossingPointOfResidueCharacteristicOnEachComponent 2)
    (hgeom : HasGeometricallyIntegralGenericComponents D.val) :
    let : ConnectedSpace D.val.supportComplement := boundaryComplement_connectedSpace D hreg
    ∀ (W : FiniteEtale D.val.supportComplement) (_hW : IsGalois W)
      {A : Type v} [CommGroup A] (e : (Aut W)ᵐᵒᵖ →* A),
      Function.Injective e → IsBoundaryUnramified D W := by
  intro hConnected
  let : ConnectedSpace D.val.supportComplement := hConnected
  intro W hW A _ e he E z hz
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro σ hσ
  let s : finiteCoverInertia D W E z := ⟨σ, hσ⟩
  have hodd : ¬ 2 ∣ Nat.card (finiteCoverInertia D W E z) :=
    not_dvd_card_finiteCoverInertia_of_normalCrossings
      D hhor hreg E 2 Nat.prime_two (hnc E.val E.property) W hW z hz
  have hinv : e (MulOpposite.op σ) = (e (MulOpposite.op σ))⁻¹ := by
    have h := e.map_isConj (finiteCoverInertia_isConj_inv D hhor hreg hgeom W hW E z hz s)
    simpa only [map_inv] using isConj_iff_eq.mp h
  have htwo : (e (MulOpposite.op σ)) ^ 2 = 1 := by
    rw [pow_two]
    exact (congrArg (fun t => e (MulOpposite.op σ) * t) hinv).trans (mul_inv_cancel _)
  have hcard : (e (MulOpposite.op σ)) ^ Nat.card (finiteCoverInertia D W E z) = 1 := by
    have h := congrArg (fun t : finiteCoverInertia D W E z => e (MulOpposite.op (t : Aut W)))
      (pow_card_eq_one' (x := s))
    simpa only [Subgroup.coe_pow, MulOpposite.op_pow, map_pow,
      Subgroup.coe_one, MulOpposite.op_one, map_one] using h
  have hone : e (MulOpposite.op σ) = 1 := orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes (Nat.prime_two.coprime_iff_not_dvd.mpr hodd)
      (orderOf_dvd_of_pow_eq_one htwo) (orderOf_dvd_of_pow_eq_one hcard))
  exact MulOpposite.op_injective (he (hone.trans (map_one e).symm))

/-- 三つの境界条件の下で、補集合は連結であり、
包含は基本群の位相的アーベル化の同型を誘導する。 -/
theorem abelianizationEquiv_of_arithmeticBoundary
    (D : X.EffectiveCartierDivisor) (hhor : IsHorizontal D)
    (hreg : D.IsAmbientRegularAlongSupport)
    (hnc : D.HasNormalCrossingPointOfResidueCharacteristicOnEachComponent 2)
    (hgeom : HasGeometricallyIntegralGenericComponents D.val) :
    ConnectedSpace D.val.supportComplement ∧
      ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω]
        (point : Spec (CommRingCat.of Ω) ⟶ D.val.supportComplement),
        ∃ e : TopologicalAbelianization π₁ᵉᵗ(point) ≃ₜ*
            TopologicalAbelianization π₁ᵉᵗ(point ≫ D.val.supportComplement.ι),
          ∀ g : π₁ᵉᵗ(point), e (QuotientGroup.mk g) =
            QuotientGroup.mk (fundamentalGroupHom D.val.supportComplement.ι point g) := by
  let : ConnectedSpace D.val.supportComplement := boundaryComplement_connectedSpace D hreg
  refine ⟨inferInstance, ?_⟩
  intro Ω _ _ point
  let f := fundamentalGroupHom D.val.supportComplement.ι point
  have hf : Function.Surjective f :=
    boundaryComplement_fundamentalGroupHom_surjective D hreg point
  have hker : f.toMonoidHom.ker = boundaryUnramifiedKernelIntersection D point :=
    ((boundary_quotient_finite_cover D hreg).choose_spec Ω point).2
  have hkill : f.toMonoidHom.ker ≤ Subgroup.closedCommutator π₁ᵉᵗ(point) := by
    intro g hg
    apply ProCGroups.Abelian.TopologicalAbelianization.mk_eq_one_iff.mp
    have hclasses : ProCGroups.Abelian.TopologicalAbelianization.mk π₁ᵉᵗ(point) g =
        ProCGroups.Abelian.TopologicalAbelianization.mk π₁ᵉᵗ(point) 1 := by
      apply ProCGroups.Abelian.TopologicalAbelianization.mk_eq_iff_finite_characters_eq.mpr
      intro A _ _ _ _ chi
      obtain ⟨W, hW, w, e, he, hchi⟩ :=
        exists_galoisObject_discreteCharacter_embedding (fiber point) chi
      have hU : IsBoundaryUnramified D W :=
        isBoundaryUnramified_of_abelian_embedding D hhor hreg hnc hgeom W hW e he
      have hgI : g ∈ boundaryUnramifiedKernelIntersection D point := hker ▸ hg
      have hgq : (let : IsGalois W := hW
          galoisObjectQuotientMonoidHom (fiber point) π₁ᵉᵗ(point) W w) g = 1 :=
        Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp
          (Subgroup.mem_iInf.mp hgI W) hW) w) hU
      calc
        chi g = e ((let : IsGalois W := hW
            galoisObjectQuotientMonoidHom (fiber point) π₁ᵉᵗ(point) W w) g) :=
          (DFunLike.congr_fun hchi g).symm
        _ = e 1 := congrArg e hgq
        _ = 1 := map_one e
        _ = chi 1 := (map_one chi).symm
    exact hclasses.trans (map_one _)
  have hinj :=
    (ProCGroups.Abelian.TopologicalAbelianization.injective_map_iff_ker_le_closedCommutator f
        hf).mpr hkill
  have hsurj := ProCGroups.Abelian.TopologicalAbelianization.surjective_map_of_surjective f hf
  let e := MulEquiv.ofBijective
    (ProCGroups.Abelian.TopologicalAbelianization.map f).toMonoidHom ⟨hinj, hsurj⟩
  have he : Continuous e := (ProCGroups.Abelian.TopologicalAbelianization.map f).continuous
  refine ⟨{ toMulEquiv := e
            continuous_toFun := he
            continuous_invFun := Continuous.continuous_symm_of_equiv_compact_to_t2
              (f := e.toEquiv) he }, ?_⟩
  intro g
  exact ProCGroups.Abelian.TopologicalAbelianization.map_apply_mk f g

end EtaleFundamentalGroups.CartierBoundary
