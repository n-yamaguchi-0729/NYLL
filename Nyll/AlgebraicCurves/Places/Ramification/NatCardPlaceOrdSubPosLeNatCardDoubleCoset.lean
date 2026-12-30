/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.DoubleCoset
public import Mathlib.GroupTheory.Index

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.Places.Restriction.OrdRestrictAlongEqNatCardAlgHom
public import Nyll.AlgebraicCurves.Places.Basic

/-! # Bounding a fibre by double cosets of Galois lifts -/

open AlgebraicCurves.Places.Proofs
open Place_ord_restrictAlong_eq_natCard_algHom_of_isGalois.ProofAuxKcA.HilbertB

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.NatCard_place_ord_sub_pos_le_natCard_doubleCoset
open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsRankOneDiscreteWithZeroMultiplicativeIntAdicValuation
  instIsTrivialOnWithZeroMultiplicativeIntAdicValuation
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
  AlgebraicCurve.Place.congrEquiv_symm_apply
  AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal
  AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply
  AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply
  AlgebraicCurve.RationalFunctionField.deg_placeOfPoint

open _root_.AlgebraicCurve
open scoped IntermediateField

namespace AlgebraicCurve
open _root_.AlgebraicCurve
namespace PlacesLeDoubleCoset
open _root_.AlgebraicCurve

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]

theorem apply_eq_self_of_mem_adjoin (ψ : L →ₐ[K] L) (t : L) (hψ : ψ t = t) {x : L}
    (hx : x ∈ K⟮t⟯) : ψ x = x := by
  exact apply_eq_of_mem_adjoin t t ψ (AlgHom.id K L) hψ rfl hx

theorem algHom_apply_algebraMap (t : L) (E : IntermediateField K⟮t⟯ L) (x : E) (hx : (x : L) = t)
    (ψ : E →ₐ[K] L) (hψ : ψ x = t) (l : K⟮t⟯) : ψ (algebraMap K⟮t⟯ E l) = l := by
  let inclusion := E.val.restrictScalars K
  have scalar : algebraMap K⟮t⟯ E l = baseHom x t inclusion hx l := by
    apply inclusion.injective
    exact (psi_baseHom x t inclusion hx l).symm
  rw [scalar]
  exact psi'_baseHom x t inclusion ψ hx hψ l

theorem isIntegral_of_apply_eq_sub (t : L) [FiniteDimensional K⟮t⟯ L]
    (E : IntermediateField K⟮t⟯ L) (x : E) (_hx : (x : L) = t)
    (ψ : E →ₐ[K] L) (hψ : ψ x = t) : ψ.toRingHom.IsIntegral := by
  exact isIntegral_of_finiteAlong ψ (finiteAlong_norm x t ψ hψ)

theorem finite_doubleCosetQuotient {Γ₀ : Type*} [Group Γ₀] (Γ Kst : Subgroup Γ₀) [Γ.FiniteIndex] :
    Finite (DoubleCoset.Quotient (Γ : Set Γ₀) (Kst : Set Γ₀)) := by
  classical
  have : Finite (Γ₀ ⧸ Γ) := Subgroup.finite_quotient_of_finiteIndex
  let D := DoubleCoset.Quotient (Γ : Set Γ₀) (Kst : Set Γ₀)
  let coset : D → Γ₀ ⧸ Γ := fun q => QuotientGroup.mk q.out⁻¹
  refine Finite.of_injective coset ?_
  intro q r eq
  have mem : r.out * q.out⁻¹ ∈ Γ := by
    change QuotientGroup.mk q.out⁻¹ = (QuotientGroup.mk r.out⁻¹ : Γ₀ ⧸ Γ) at eq
    simpa only [inv_inv] using QuotientGroup.eq.mp eq.symm
  apply (DoubleCoset.out_eq' (H := Γ) (K := Kst) q).symm.trans
  refine Eq.trans ?_ (DoubleCoset.out_eq' (H := Γ) (K := Kst) r)
  exact DoubleCoset.eq.mpr ⟨_, mem, 1, Kst.one_mem, by rw [mul_one, inv_mul_cancel_right]⟩

end AlgebraicCurve.PlacesLeDoubleCoset

open _root_.AlgebraicCurve
open scoped IntermediateField

open NatCard_place_ord_sub_pos_le_natCard_doubleCoset.AlgebraicCurve.PlacesLeDoubleCoset in
theorem _root_.AlgebraicCurve.natCard_place_ord_sub_pos_le_natCard_doubleCoset
    (K : Type*) [Field K] [IsAlgClosed K] {L : Type*} [Field L] [Algebra K L]
    (t : L) (hfin : FiniteDimensional K⟮t⟯ L) (hgal : IsGalois K⟮t⟯ L)
    {Γ₀ : Type*} [Group Γ₀] (σ : Γ₀ →* (L ≃ₐ[K⟮t⟯] L)) (hσ : Function.Surjective σ)
    (Γ Kst : Subgroup Γ₀) [Γ.FiniteIndex]
    (E : IntermediateField K⟮t⟯ L) (hE : ∀ γ ∈ Γ, ∀ e : E, σ γ (e : L) = e)
    (c : K) (W : AlgebraicCurve.Place K L) (hW : 0 < W.ord (t - algebraMap K L c))
    (hD : ∀ k ∈ Kst, AlgebraicCurve.SemilinearAut.ofAlgAut ((σ k).restrictScalars K) • W = W)
    (x : E) (hx : (x : L) = t) :
    Nat.card {P : AlgebraicCurve.Place K E // 0 < P.ord (x - algebraMap K E c)} ≤
      Nat.card (DoubleCoset.Quotient (Γ : Set Γ₀) (Kst : Set Γ₀)) := by
  classical
  have : FiniteDimensional K⟮t⟯ L := hfin
  have : IsGalois K⟮t⟯ L := hgal
  let inclusion := E.val.restrictScalars K
  let integral : ∀ ψ : E →ₐ[K] L, ψ x = t → ψ.toRingHom.IsIntegral :=
    fun ψ h => isIntegral_of_apply_eq_sub t E x hx ψ h
  obtain ⟨_, _, cover, same, _⟩ := Place.ord_restrictAlong_eq_natCard_algHom_of_isGalois
    K x t c inclusion hx hfin hgal integral W hW
  let T := {P : Place K E // 0 < P.ord (x - algebraMap K E c)}
  -- Choose an embedding and a lift for each point. Distinct points must have
  -- different double cosets, independently of the choices.
  choose ψ ht point using fun P : T => cover P.val P.property
  have lift (P : T) : ∃ g : Γ₀, ∀ e : E, σ g (e : L) = ψ P e := by
    obtain ⟨τ, comm⟩ := exists_algEquiv_comp_eq x t inclusion (ψ P) hx (ht P)
    obtain ⟨g, eq⟩ := hσ τ
    exact ⟨g, by rw [eq]; exact comm⟩
  choose g action using lift
  have : Finite (DoubleCoset.Quotient (Γ : Set Γ₀) (Kst : Set Γ₀)) :=
    finite_doubleCosetQuotient Γ Kst
  refine Nat.card_le_card_of_injective (fun P : T => DoubleCoset.mk Γ Kst (g P)⁻¹) ?_
  intro P Q eq
  obtain ⟨a, ha, b, hb, rel⟩ := DoubleCoset.eq.mp eq
  have transfer : g Q = b⁻¹ * ((g P) * a⁻¹) := by
    rw [← inv_inv (g Q), rel, mul_inv_rev, mul_inv_rev, inv_inv]
  apply Subtype.ext
  rw [← point P, ← point Q]
  apply (same (ψ P) (ψ Q) (ht P) (ht Q)).mpr
  refine ⟨σ b⁻¹, hD _ (Kst.inv_mem hb), AlgHom.ext fun e => ?_⟩
  change ψ Q e = σ b⁻¹ (ψ P e)
  rw [← action Q e, ← action P e, transfer, map_mul, map_mul, AlgEquiv.mul_apply,
    AlgEquiv.mul_apply, hE _ (Γ.inv_mem ha) e]

end AlgebraicCurves.Places.Proofs.NatCard_place_ord_sub_pos_le_natCard_doubleCoset
end ProofImplementation
