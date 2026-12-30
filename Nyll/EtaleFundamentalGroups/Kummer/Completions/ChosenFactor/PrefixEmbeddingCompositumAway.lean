/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.RegularSystem
public import Nyll.EtaleFundamentalGroups.Kummer.Completions.GenericTensorTower.ChosenFactorCompositum
public import StacksFrontier.RingTheory.IntegrallyClosed.Stability
public import Nyll.EtaleFundamentalGroups.Purity.SpecialLocal.DimensionTwo.IntegralClosure.HeightTwo
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The literal prefix compositum selected by a completed chosen factor

Let `C` be the finite etale residue lift of a complete regular pair and let
`P` be the fraction field of its completed one-root chosen factor.  A
concrete embedding of a finite prefix field `M` into `P` selects an actual
compositum of `M` and `Frac(C)` inside that same `P`.

The theorem below exposes the corresponding literal maximal ideal of
`Frac(C) tensor[Frac(A)] M`.  It also constructs the component embedding
back into `P`, proves both tensor-coordinate formulas, and transports the
original prefix boundary Away statement to the normalization of that
literal component.  No tensor factor, comparison equivalence, or
normalization statement is supplied as an input.
-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace EtaleFundamentalGroups.Kummer

universe u

/-! The scalar tower used by the literal component is generated from the
common integral coordinates, rather than requested from its caller. -/

theorem regularPair_fractionFieldTower_of_finiteEtale_commonTarget
    {A C F KC P : Type u}
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing C] [IsLocalRing C] [Algebra A C]
    [Module.Finite A C] [Algebra.Etale A C]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field KC] [Algebra C KC] [IsFractionRing C KC]
    [Algebra A KC] [IsScalarTower A C KC]
    [Algebra F KC] [IsScalarTower A F KC]
    [Field P] [Algebra A P] [Algebra C P]
    [IsScalarTower A C P]
    [Algebra F P] [IsScalarTower A F P]
    [Algebra KC P] [IsScalarTower C KC P]
    (y z : A)
    (hreg : RingTheory.Sequence.IsRegular A [y, z])
    (hgen : Ideal.ofList [y, z] = IsLocalRing.maximalIdeal A) :
    IsScalarTower F KC P := by
  let : IsDomain A := isDomain_of_regularSystem [y, z] hreg hgen
  let : Algebra.IsIntegral A C := Algebra.IsIntegral.of_finite A C
  let : IsLocalHom (algebraMap A C) :=
    Algebra.IsIntegral.isLocalHom A C
  have hgeometryC :=
    finiteEtale_regularSystem_geometry
      (A := A) (C := C) (ps := [y, z]) hreg hgen
  let : IsDomain C := hgeometryC.2.1
  exact fractionFieldTower_of_common_integral_base
    (A := A) (C := C) (F := F) (KC := KC) (P := P)

/-- Transport a selected maximal ideal along an equivalence of left tensor factors. -/
abbrev prefixTensorMaximalComap
    {F K K' M : Type u} [Field F] [Field K] [Field K'] [Field M]
    [Algebra F K] [Algebra F K'] [Algebra F M]
    (e : K ≃ₐ[F] K') (J : Ideal (K' ⊗[F] M)) (hJ : J.IsMaximal) :
    {I : Ideal (K ⊗[F] M) // I.IsMaximal} :=
  let σ := (Algebra.TensorProduct.congr e (AlgEquiv.refl : M ≃ₐ[F] M)).toRingEquiv
  ⟨J.comap σ.toRingHom,
    @Ideal.comap_isMaximal_of_equiv (K ⊗[F] M) (K' ⊗[F] M) _ _ σ J hJ⟩

/-- A concrete prefix embedding into the fraction field of a completed
chosen factor internally selects its literal finite-residue-lift tensor
component and carries the prefix boundary Away property to that component.

The `C → KC → P` tower and the two common `A`-actions are the root-coordinate
compatibility produced by the completed one-root chosen factor.  The
`F → KC → P` tower is then generated from those integral coordinates.  The
ideal `mKC` is not chosen existentially: it is the pullback of the kernel of
the actual-compositum product map determined by that tower and `fPrefix`. -/
theorem
    completeRegularPair_prefixEmbedding_actualCompositum_boundaryAway
    {A C F KC M P : Type u}
    [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing C] [IsLocalRing C] [Algebra A C]
    [Module.Finite A C] [Algebra.Etale A C]
    [Field F] [Algebra A F] [IsFractionRing A F]
    [Field KC] [Algebra C KC] [IsFractionRing C KC]
    [Algebra A KC] [IsScalarTower A C KC]
    [Algebra F KC] [IsScalarTower A F KC]
    [Field M] [Algebra A M] [Algebra F M]
    [IsScalarTower A F M] [FiniteDimensional F M]
    [Algebra.IsSeparable F M]
    [Field P] [Algebra A P] [Algebra C P]
    [IsScalarTower A C P]
    [Algebra F P] [IsScalarTower A F P]
    [Algebra KC P] [IsScalarTower C KC P]
    (y z : A)
    (hreg : RingTheory.Sequence.IsRegular A [y, z])
    (hgen : Ideal.ofList [y, z] = IsLocalRing.maximalIdeal A)
    (_hdim : ringKrullDim A = ((2 : ℕ∞) : WithBot ℕ∞))
    (fPrefix : M →ₐ[F] P)
    (hAway :
      (Localization.awayMap
        (algebraMap A (integralClosure A M)) y).Etale) :
    let hTowerFKCP : IsScalarTower F KC P :=
      regularPair_fractionFieldTower_of_finiteEtale_commonTarget
        (A := A) (C := C) (F := F) (KC := KC) (P := P)
        y z hreg hgen
    let : IsScalarTower F KC P := hTowerFKCP
    let fKC : KC →ₐ[F] P := IsScalarTower.toAlgHom F KC P
    let Eimage : IntermediateField F P := fPrefix.fieldRange
    let Kimage : IntermediateField F P := fKC.fieldRange
    let hfiniteEimage : FiniteDimensional F Eimage :=
      fPrefix.toLinearMap.finiteDimensional_range
    let : FiniteDimensional F Eimage := hfiniteEimage
    let eGeneric : (F ⊗[F] M) ≃ₐ[F] Eimage :=
      (Algebra.TensorProduct.lid F M).trans fPrefix.equivFieldRange
    let mActual := actualCompositumGenericComponentIdeal
      (A := F) (T := M) (F := F) (Omega := P)
      Eimage Kimage eGeneric
    let hmActual : mActual.IsMaximal :=
      actualCompositumGenericComponentIdeal_isMaximal
        Eimage Kimage eGeneric
    let eKC : KC ≃ₐ[F] Kimage := fKC.equivFieldRange
    let selected := prefixTensorMaximalComap (K' := Kimage) (M := M) eKC mActual hmActual
    let mKC := selected.val
    let : mKC.IsMaximal := selected.property
    let Omega := GenericTensorFieldComponent mKC
    let : Algebra C Omega :=
      genericTensorFieldComponentLeftScalarAlgebra (R := C) mKC
    ∃ omegaToP : Omega →ₐ[KC] P,
      Function.Injective omegaToP ∧
        (∀ x : KC,
          omegaToP (genericTensorFieldComponentLeft mKC x) =
            algebraMap KC P x) ∧
        (∀ c : C,
          omegaToP
              (genericTensorFieldComponentLeft mKC
                (algebraMap C KC c)) =
            algebraMap C P c) ∧
        (∀ x : M,
          omegaToP (genericTensorFieldComponentRight mKC x) =
            fPrefix x) ∧
        letI : Algebra Omega P := omegaToP.toRingHom.toAlgebra
        IsScalarTower KC Omega P ∧
          (Localization.awayMap
            (algebraMap C (integralClosure C Omega))
            (algebraMap A C y)).Etale := by
  classical
  intro hTowerFKCP suppliedTowerFKCP fKC Eimage Kimage hfiniteEimage suppliedFiniteEimage eGeneric
    mActual hmActual eKC selected mKC suppliedMaximalKC Omega suppliedComponentAlgebra
  let : IsDomain A := isDomain_of_regularSystem [y, z] hreg hgen
  let : IsRegularLocalRing A :=
    isRegularLocalRing_of_regularSystem [y, z] hreg hgen
  let : Algebra.IsIntegral A C := Algebra.IsIntegral.of_finite A C
  let : IsLocalHom (algebraMap A C) :=
    Algebra.IsIntegral.isLocalHom A C
  have hgeometryC :=
    finiteEtale_regularSystem_geometry
      (A := A) (C := C) (ps := [y, z]) hreg hgen
  let : IsNoetherianRing C := hgeometryC.1
  let : IsDomain C := hgeometryC.2.1
  let yC := algebraMap A C y
  let : IsRegularLocalRing C := hgeometryC.2.2.2.2.1
  let : IsIntegrallyClosed C := _root_.isIntegrallyClosed_of_isRegularLocalRing C
  let C₀ := integralClosure A M
  let : Module.Finite A C₀ :=
    SpecialLocalPurity.integralClosure_finite_of_isRegularLocalRing (K := F)
  let : IsFractionRing C₀ M :=
    IsIntegralClosure.isFractionRing_of_finite_extension A F M C₀
  let : FaithfulSMul A C₀ :=
    (faithfulSMul_iff_algebraMap_injective A C₀).mpr fun x w hxw ↦ by
      apply (IsFractionRing.injective A F)
      apply (algebraMap F M).injective
      have hxM := congrArg (fun c : C₀ ↦ (c : M)) hxw
      change algebraMap A M x = algebraMap A M w at hxM
      rwa [IsScalarTower.algebraMap_apply A F M x,
        IsScalarTower.algebraMap_apply A F M w] at hxM
  have hyne : y ≠ 0 :=
    (prime_of_mem_regularSystem hreg hgen List.mem_cons_self).ne_zero
  have hAwayOmega :
      (Localization.awayMap
        (algebraMap C (integralClosure C Omega)) yC).Etale := by
    simpa only [yC, C₀, Omega] using
      (localization_away_integralClosure_genericTensorFieldComponent_etale_of_awayMap
        (A := A) (C := C₀) (D := C)
        (F := F) (E := M) (K := KC)
        y hyne hAway mKC)
  -- The defining kernel makes the product map descend directly to the chosen component.
  let eTensorKC := Algebra.TensorProduct.congr eKC (AlgEquiv.refl : M ≃ₐ[F] M)
  let φ := actualCompositumGenericComponentMap Eimage Kimage eGeneric
  let ω : Omega →+* (Eimage ⊔ Kimage : IntermediateField F P) :=
    Ideal.Quotient.lift mKC (φ.toRingHom.comp eTensorKC.toRingEquiv.toRingHom)
      (fun _ hx => hx)
  have hω (x : KC) (t : M) :
      (ω (Ideal.Quotient.mk mKC (x ⊗ₜ[F] t)) : P) = (φ (eKC x ⊗ₜ[F] t) : P) := rfl
  let omegaToP : Omega →ₐ[KC] P :=
    { toRingHom := (Eimage ⊔ Kimage : IntermediateField F P).val.toRingHom.comp ω
      commutes' := fun x => (hω x 1).trans
        (actualCompositumGenericComponentMap_tmul_left_coe Eimage Kimage eGeneric (eKC x)) }
  let : Algebra Omega P := omegaToP.toRingHom.toAlgebra
  refine ⟨omegaToP, omegaToP.injective, omegaToP.commutes, fun c =>
    (omegaToP.commutes (algebraMap C KC c)).trans (IsScalarTower.algebraMap_apply C KC P c).symm,
    fun x => (hω 1 x).trans ?_, IsScalarTower.of_algebraMap_eq fun x => (omegaToP.commutes x).symm,
    hAwayOmega⟩
  rw [map_one]
  refine (actualCompositumGenericComponentMap_tmul_right_coe Eimage Kimage eGeneric x).trans ?_
  simpa only [eGeneric, AlgEquiv.trans_apply, Algebra.TensorProduct.lid_tmul, one_smul]
    using AlgHom.equivFieldRange_apply_coe (f := fPrefix) x

end EtaleFundamentalGroups.Kummer

end
