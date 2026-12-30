/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Divisors.IntegerBoundaryComponents
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.Inertia
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.Quotient
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.InertiaOrder
public import Nyll.EtaleFundamentalGroups.GaloisCategories.GaloisObjectQuotient
public import Nyll.EtaleFundamentalGroups.GeometricFiber.RegularBoundarySurjective
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv
public import Nyll.SchemeTheory.Divisors.ArithmeticBoundary
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Fundamental groups across an arithmetic boundary

When every component has a normal-crossings point in each prime residue characteristic, the
complement is connected and its inclusion induces an isomorphism on fundamental groups. For a
fixed finite Galois cover, it suffices to test the primes dividing its degree.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

open AlgebraicGeometry.CartierBoundary

namespace EtaleFundamentalGroups.CartierBoundary

variable {X : Scheme.{u}} [ConnectedSpace X] [IsLocallyNoetherian X]

/-- A finite Galois cover has trivial boundary stabilizers if each boundary
component has a normal-crossings point in every prime residue characteristic
dividing the order of its deck group. -/
theorem boundaryUnramified_of_normalCrossingPoints_at_card_primes
    (D : X.EffectiveCartierDivisor) (hhor : IsHorizontal D)
    (hreg : D.IsAmbientRegularAlongSupport) :
    let : ConnectedSpace D.val.supportComplement := boundaryComplement_connectedSpace D hreg
    ∀ (W : FiniteEtale D.val.supportComplement) (_hW : IsGalois W),
      (∀ p : ℕ, p.Prime → p ∣ Nat.card (Aut W) →
        D.HasNormalCrossingPointOfResidueCharacteristicOnEachComponent p) →
      IsBoundaryUnramified D W := by
  intro hConnected W hW hnc E z hz
  have hcard : Nat.card (finiteCoverInertia D W E z) = 1 := by
    apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
    intro p hp hpdvd
    have hpW : p ∣ Nat.card (Aut W) :=
      hpdvd.trans (finiteCoverInertia D W E z).card_subgroup_dvd_card
    exact not_dvd_card_finiteCoverInertia_of_normalCrossings D hhor hreg E p hp
      (hnc p hp hpW E.val E.property) W hW z hz hpdvd
  have : Subsingleton (finiteCoverInertia D W E z) :=
    (Nat.card_eq_one_iff_unique.mp hcard).1
  apply le_antisymm ?_ bot_le
  intro σ hσ
  apply Subgroup.mem_bot.mpr
  exact congrArg Subtype.val
    (Subsingleton.elim (⟨σ, hσ⟩ : finiteCoverInertia D W E z) 1)

/-- 水平境界の各成分に全ての素数についてその剰余標数の正規交差点があれば、
境界の補集合は連結であり、包含が étale 基本群の位相群同型を誘導する。 -/
theorem fundamentalGroupEquiv_of_normalCrossingsAtAllPrimes
    (D : X.EffectiveCartierDivisor) (hhor : IsHorizontal D)
    (hreg : D.IsAmbientRegularAlongSupport)
    (hnc : ∀ p : ℕ, p.Prime →
      D.HasNormalCrossingPointOfResidueCharacteristicOnEachComponent p) :
    ConnectedSpace D.val.supportComplement ∧
      ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω]
        (point : Spec (CommRingCat.of Ω) ⟶ D.val.supportComplement),
        ∃ e : π₁ᵉᵗ(point) ≃ₜ* π₁ᵉᵗ(point ≫ D.val.supportComplement.ι),
          ∀ g : π₁ᵉᵗ(point), e g = fundamentalGroupHom D.val.supportComplement.ι point g := by
  obtain ⟨hU, hquotient⟩ := boundary_quotient_finite_cover D hreg
  let _ : ConnectedSpace D.val.supportComplement := hU
  refine ⟨hU, ?_⟩
  intro Ω _ _ point
  have hunramified : ∀ (W : FiniteEtale D.val.supportComplement)
      (_hW : IsGalois W), IsBoundaryUnramified D W := by
    intro W hW
    exact boundaryUnramified_of_normalCrossingPoints_at_card_primes D hhor hreg W hW
      (fun p hp _ => hnc p hp)
  let f : π₁ᵉᵗ(point) →ₜ* π₁ᵉᵗ(point ≫ D.val.supportComplement.ι) :=
    fundamentalGroupHom D.val.supportComplement.ι point
  have hsurjective : Function.Surjective f := (hquotient Ω point).1
  have hkernel : f.toMonoidHom.ker = ⊥ := by
    change (fundamentalGroupHom D.val.supportComplement.ι point).toMonoidHom.ker = ⊥
    rw [(hquotient Ω point).2]
    apply le_antisymm ?_ bot_le
    intro g hg
    have hall : g ∈ ⨅ (W : FiniteEtale D.val.supportComplement)
        (hW : IsGalois W) (w : (fiber point).obj W),
        (let : IsGalois W := hW
         galoisObjectQuotientMonoidHom (fiber point) π₁ᵉᵗ(point) W w).ker := by
      simp only [boundaryUnramifiedKernelIntersection, Subgroup.mem_iInf] at hg
      simp only [Subgroup.mem_iInf]
      intro W hW w
      exact hg W hW w (hunramified W hW)
    rw [iInf_galoisObjectQuotientMonoidHom_ker] at hall
    exact hall
  have hbijective : Function.Bijective f :=
    ⟨f.toMonoidHom.ker_eq_bot_iff.mp hkernel, hsurjective⟩
  refine ⟨ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2
    f.toMonoidHom f.continuous_toFun hbijective, ?_⟩
  intro g
  exact ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2_apply
    f.toMonoidHom f.continuous_toFun hbijective g

end EtaleFundamentalGroups.CartierBoundary
