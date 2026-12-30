/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineOpenCoverKaehler
public import Nyll.AlgebraicCurves.Differentials.Kaehler.FunctionField
public import Nyll.AlgebraicCurves.Differentials.Regular.Regular
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverKaehlerToFunctionFieldMemRegularDifferentials
public import Nyll.AlgebraicCurves.Places.ValuationRings.RangeStalkEq
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech

import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.Etale.Kaehler
import StacksFrontier.RingTheory.Kaehler.Basic
import Nyll.AlgebraicCurves.Differentials.Regular.Polar
import Nyll.SchemeTheory.LocalGeometry.SmoothnessDefect

/-! # Regular differentials by localization of the cotangent module

A differential at a place lifts to the stalk. Localizing the chart module
of differentials at this point clears one denominator for the whole form.
The range on the chart is then detected at maximal ideals.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicCurve
open AlgebraicGeometry.Scheme.TwoAffineOpenCover

universe u

namespace AlgebraicCurve

private theorem local_range_test {R M N : Type*} [CommRing R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N) (n : N)
    (test : ∀ P : Ideal R, ∀ [P.IsMaximal], ∃ s : P.primeCompl, s.val • n ∈ LinearMap.range f) :
    n ∈ LinearMap.range f := by
  apply Submodule.mem_of_localization_maximal _ (fun P _ =>
    LocalizedModule.mkLinearMap P.primeCompl N)
  intro P hP
  obtain ⟨s, hs⟩ := test P
  exact ⟨s.val • n, hs, s, IsLocalizedModule.mk'_eq_iff.mpr (map_smul _ s.val n)⟩

private theorem clear_stalk_form (k R B F : Type u) [Field k] [CommRing R]
    [CommRing B] [Field F] [Algebra k R] [Algebra k B] [Algebra k F]
    [Algebra R B] [Algebra R F] [Algebra B F]
    [IsScalarTower k R B] [IsScalarTower k R F] [IsScalarTower k B F] [IsScalarTower R B F]
    (S : Submonoid R) [IsLocalization S B] (ω : Ω[B⁄k]) :
    ∃ s : S, s.val • KaehlerDifferential.map k k B F ω ∈
      LinearMap.range (KaehlerDifferential.map k k R F) := by
  have : IsLocalizedModule S (KaehlerDifferential.map k k R B) :=
    KaehlerDifferential.isLocalizedModule_map k R B S
  obtain ⟨⟨α, s⟩, eq⟩ := IsLocalizedModule.surj S (KaehlerDifferential.map k k R B) ω
  let L := (KaehlerDifferential.map k k B F).restrictScalars R
  change s.val • ω = KaehlerDifferential.map k k R B α at eq
  refine ⟨s, α, ?_⟩
  exact (LinearMap.congr_fun (KaehlerDifferential.map_comp_map k R B F) α).symm.trans
    ((congrArg L eq.symm).trans (map_smul L s.val ω))

theorem exists_kaehlerToFunctionField_eq_of_forall_mem_placesOf_exists_eq_smul_dCoord
    {k : Type u} [Field k] {X : Scheme.{u}} (c : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [SmoothOfRelativeDimension 1 c]
    (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (η : let := (baseToFunctionField c).toAlgebra; Ω[X.functionField⁄k])
    (hη : let := (baseToFunctionField c).toAlgebra
      ∀ v : Place k X.functionField, v ∈ placesOf c U → ∃ f ∈ v.toValuationSubring, η = f •
        v.dCoord) :
    let := Scheme.TwoAffineOpenCover.algebraOfHom c U
    let := (baseToFunctionField c).toAlgebra
    ∃ ω : Ω[Γ(X, U)⁄k], kaehlerToFunctionField c U ω = η := by
  intro sections coeff
  have := sectionTower c U
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace c
  refine local_range_test (KaehlerDifferential.map k k Γ(X, U) X.functionField) η ?_
  intro P maxP
  let p : PrimeSpectrum Γ(X, U) := ⟨P, maxP.isPrime⟩
  let x := hU.fromSpec p
  have hx : x ∈ U := by
    have mem : x ∈ Set.range hU.fromSpec := ⟨p, rfl⟩
    rwa [hU.range_fromSpec] at mem
  have closed : x ∈ closedPoints X := by
    change p ∈ hU.fromSpec ⁻¹' closedPoints X
    rw [hU.fromSpec.isOpenEmbedding.preimage_closedPoints]
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mpr maxP
  obtain ⟨v, hv⟩ := exists_place_range_stalk_eq c x closed
  obtain ⟨a, ha, eq⟩ := hη v ⟨x, hx, closed, hv⟩
  let B := X.presheaf.stalk x
  let : Algebra Γ(X, U) B := X.presheaf.algebra_section_stalk (⟨x, hx⟩ : U)
  let : Algebra k B := NeronModelInfra.stalkAlgebra c x
  have : IsScalarTower k Γ(X, U) B :=
    SchemeTheory.LocalGeometry.SmoothnessDefect.sectionsAlgebra_isScalarTower c U x hx
  have : IsScalarTower Γ(X, U) B X.functionField := functionField_isScalarTower X U ⟨x, hx⟩
  have : IsScalarTower k B X.functionField := by
    refine IsScalarTower.of_algebraMap_eq fun r => ?_
    rw [IsScalarTower.algebraMap_apply k Γ(X, U) B,
      ← IsScalarTower.algebraMap_apply Γ(X, U) B X.functionField,
      ← IsScalarTower.algebraMap_apply k Γ(X, U) X.functionField]
  have : IsLocalization.AtPrime B P := hU.isLocalization_stalk' p hx
  have lift (f : X.functionField) (mem : f ∈ v.toValuationSubring) :
      ∃ b : B, algebraMap B X.functionField b = f := by
    change f ∈ (algebraMap (X.presheaf.stalk x) X.functionField).range
    rw [hv]
    exact mem
  obtain ⟨b, eb⟩ := lift a ha
  obtain ⟨t, et⟩ := lift v.uniformizer v.uniformizer_mem_toValuationSubring
  have fromStalk : η = KaehlerDifferential.map k k B X.functionField
      (b • KaehlerDifferential.D k B t) := by
    rw [map_smul, KaehlerDifferential.map_D, ← algebraMap_smul X.functionField,
      eb, et]
    exact eq
  rw [fromStalk]
  exact clear_stalk_form k Γ(X, U) B X.functionField P.primeCompl _

theorem chart_form_injective {k : Type u} [Field k] {X : Scheme.{u}} (c : X ⟶ Spec (.of k))
    [IsIntegral X] [SmoothOfRelativeDimension 1 c] (U : X.Opens) (hu : IsAffineOpen U)
    [Nonempty U] : Function.Injective (kaehlerToFunctionField c U) := by
  let := algebraOfHom c U
  let := (baseToFunctionField c).toAlgebra
  have := sectionTower c U
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : IsDomain Γ(X, U) := IsIntegral.component_integral U
  have chart : Smooth (Spec.map (CommRingCat.ofHom ((algebraOfHom c U).algebraMap))) := by
    rw [specMap_algebraMap_eq_fromSpec_comp c hu]
    infer_instance
  have : Algebra.Smooth k Γ(X, U) := RingHom.smooth_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp chart)
  have : IsFractionRing Γ(X, U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hu
  let S := nonZeroDivisors Γ(X, U)
  let m := KaehlerDifferential.map k k Γ(X, U) X.functionField
  have : IsLocalizedModule S m := KaehlerDifferential.isLocalizedModule_map k _ _ S
  exact (IsLocalizedModule.injective_iff_isRegular S m).mpr fun s =>
    IsSMulRegular.of_ne_zero (nonZeroDivisors.coe_ne_zero s)

end AlgebraicCurve

namespace AlgebraicGeometry.Scheme.TwoAffineOpenCover

theorem exists_linearEquiv_kaehlerSectionsH0_regularDifferentials_apply_eq_kaehlerToFunctionField
    {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} (𝒱 : X.TwoAffineOpenCover)
    (c : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [IsProper c] [SmoothOfRelativeDimension 1 c] [Nonempty 𝒱.U0] [Nonempty 𝒱.U1] :
    let := (baseToFunctionField c).toAlgebra
    ∃ eΩ : ↥((𝒱.kaehlerSections c).H0) ≃ₗ[k] ↥(regularDifferentials k X.functionField),
      ∀ ω : ↥((𝒱.kaehlerSections c).H0),
        (eΩ ω : Ω[X.functionField⁄k]) = kaehlerToFunctionField c 𝒱.U0 ω.val.1 := by
  intro coeff
  have generic (V : X.Opens) [Nonempty V] : genericPoint X ∈ V :=
    ((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr
      (by
        obtain ⟨⟨x, hx⟩⟩ := (inferInstance : Nonempty V)
        exact ⟨x, trivial, hx⟩)
  have : Nonempty (𝒱.U0 ⊓ 𝒱.U1 : X.Opens) := ⟨⟨genericPoint X, generic 𝒱.U0, generic 𝒱.U1⟩⟩
  let L : (𝒱.kaehlerSections c).H0 →ₗ[k] regularDifferentials k X.functionField :=
    { toFun := fun w => ⟨_, 𝒱.kaehlerToFunctionField_mem_regularDifferentials c w⟩
      map_add' := fun w v => Subtype.ext (map_add (kaehlerToFunctionField c 𝒱.U0) w.val.1 v.val.1)
      map_smul' := fun r w => Subtype.ext (map_smul (kaehlerToFunctionField c 𝒱.U0) r w.val.1) }
  have unique (w : (𝒱.kaehlerSections c).H0) (η : regularDifferentials k X.functionField)
      (eq : L w = η) : kaehlerToFunctionField c 𝒱.U0 w.val.1 = η.val ∧
      kaehlerToFunctionField c 𝒱.U1 w.val.2 = η.val := by
    subst η
    exact ⟨rfl, (𝒱.kaehlerToFunctionField_fst_eq_snd_of_mem_H0 c w).symm⟩
  refine ⟨LinearEquiv.ofBijective L ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro x y h
    obtain ⟨e, f⟩ := unique x (L y) h
    exact Subtype.ext (Prod.ext (chart_form_injective c _ 𝒱.isAffineOpen_U0 e)
      (chart_form_injective c _ 𝒱.isAffineOpen_U1 (f.trans (unique y (L y) rfl).2.symm)))
  · intro η
    have lift (U : X.Opens) (aff : IsAffineOpen U) [Nonempty U] :=
      exists_kaehlerToFunctionField_eq_of_forall_mem_placesOf_exists_eq_smul_dCoord c U aff
        η.val (fun v _ => mem_regularDifferentials_iff.mp η.property v)
    obtain ⟨x, hx⟩ := lift 𝒱.U0 𝒱.isAffineOpen_U0
    obtain ⟨y, hy⟩ := lift 𝒱.U1 𝒱.isAffineOpen_U1
    refine ⟨⟨(x, y), (TwoChartCech.Sections.mem_H0_iff _ _).mpr ?_⟩, Subtype.ext hx⟩
    apply chart_form_injective c _ 𝒱.isAffineOpen_inf
    exact (𝒱.kaehlerToFunctionField_r0 c x).trans (hx.trans
      (hy.symm.trans (𝒱.kaehlerToFunctionField_r1 c y).symm))

end AlgebraicGeometry.Scheme.TwoAffineOpenCover
