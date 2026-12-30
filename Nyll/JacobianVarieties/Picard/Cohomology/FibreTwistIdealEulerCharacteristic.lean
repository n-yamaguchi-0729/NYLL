/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModuleMaps
public import Nyll.AlgebraicCurves.Geometry.Picard.AbelJacobi.AbelJacobiFamily
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.PullbackSectionTwistIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealIsoPullbackModuleComparison
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomFiniteFinrankSubschemeIotaKerPow
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.RelativeDivisorEulerCharTensorLineBundleEq
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.InvertibleIdealEulerCharSectionsOfTensorInvModuleEq
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFinrankH1SectionsOfUnitEqFinrankH0EqOne
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.InvertibleSectionIdeal
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.InvertibleISupportedIn
public import Nyll.SchemeTheory.CategoryTheory.MonoidalCategoryIsoTensorIsoTensorUnit
public import Nyll.JacobianVarieties.Picard.LineBundles.InvertibleComapSectionIdealPowComapI
public import Nyll.JacobianVarieties.Picard.LineBundles.FiniteFinrankSubschemeComapSectionIdealPowComapI
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.InverseIdealPowerEulerCharacteristic
public import Nyll.SchemeTheory.Modules.Functoriality.IsoPullbackPullback

/-! # Euler characteristic of a twisted ideal on a fibre -/

public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra
  AlgebraicCurve

namespace AlgebraicGeometry.RelPicard

/-- A positive and a negative twist contribute their signed degrees on the same test curve. -/
theorem Component.twistedEuler {k : Type u} [Field k] {X Y : Scheme.{u}}
    (ι : Y ⟶ X) (y : Y ⟶ Spec (.of k)) (V : Y.TwoAffineOpenCover)
    {I J : X.IdealSheafData} {a b : ℤ}
    (pos : Scheme.IdealSheafData.HasEulerDegree ι y V I a)
    (neg : Scheme.IdealSheafData.HasEulerDegree ι y V J b)
    {M : X.Modules} (line : Scheme.Modules.IsInvertible M) :
    V.eulerNumber y ((Scheme.Modules.pullback ι).obj (M ⊗ (I.invModule ⊗ J.module))) =
      V.eulerNumber y ((Scheme.Modules.pullback ι).obj M) - b + a := by
  let move : M ⊗ (I.invModule ⊗ J.module) ≅ I.invModule ⊗ (J.module ⊗ M) :=
    β_ _ _ ≪≫ α_ _ _ _
  refine (V.eulerNumber_iso y ((Scheme.Modules.pullback ι).mapIso move)).trans ?_
  exact (pos.twist (neg.invertible.isInvertible_module.tensor line)).trans
    (congrArg (· + a) (neg.untwist line))

theorem eulerChar_pullback_fibreModule_tensor_sectionTwist_tensor_idealModule_eq
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (hεU : Set.range ε.val ⊆ (U : Set C))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) {r e : ℕ} (D : RelEffCartierDiv c e t) (hDU
      : D.SupportedIn U)
    {k : Type u} [Field k] [IsAlgClosed k] (pt : Spec (CommRingCat.of k) ⟶ T)
    {F₁ : Type u} [Field F₁] [Algebra k F₁] (M₁ : CurveModel k F₁)
    (i₁ : M₁.C ⟶ pullback (pullback.snd c t) pt) (hi₁ : i₁ ≫ fibreAt c t pt = M₁.toBase)
    (W₁ : (pullback (pullback.snd c t) pt).Opens) [IsOpenImmersion ((i₁ ⁻¹ᵁ W₁).ι ≫ i₁)]
    (hW₁ : (W₁ : Set ↥(pullback (pullback.snd c t) pt)) ⊆ Set.range i₁.base)
    (hD : ∀ y : ↥(pullback (pullback.snd c t) pt), (pullback.fst (pullback.snd c t) pt).base y ∈
      D.I.support → y ∈ W₁)
    (hε : ∀ y : ↥(pullback (pullback.snd c t) pt), (pullback.fst (pullback.snd c t) pt).base y ∈
      Set.range (rigSection c t ε).base → y ∈ W₁)
    (LL : (pullback c t).Modules) (hLL : Scheme.Modules.IsInvertible LL)
    (hLL₁ : ∀ 𝒲' : M₁.C.TwoAffineOpenCover,
      (Module.finrank k ↥(𝒲'.sectionsOf M₁.toBase ((Scheme.Modules.pullback i₁).obj (fibreModule c
        t pt LL))).H0 : ℤ) -
        Module.finrank k (𝒲'.sectionsOf M₁.toBase ((Scheme.Modules.pullback i₁).obj (fibreModule c
          t pt LL))).H1 = 1)
    (g s : ℕ) (hr : g + e = r) (hs : s = g + 1) :
    ∀ 𝒲' : M₁.C.TwoAffineOpenCover,
      (Module.finrank k ↥(𝒲'.sectionsOf M₁.toBase ((Scheme.Modules.pullback i₁).obj (fibreModule c
        t pt (LL ⊗ (sectionTwist c ε t r ⊗ D.idealModule))))).H0 : ℤ) -
        Module.finrank k (𝒲'.sectionsOf M₁.toBase ((Scheme.Modules.pullback i₁).obj (fibreModule c
          t pt (LL ⊗ (sectionTwist c ε t r ⊗ D.idealModule))))).H1 = s
    := by
  intro V
  let ψ := i₁ ≫ pullback.fst (pullback.snd c t) pt
  have transfer (M : (pullback c t).Modules) :=
    V.eulerNumber_iso M₁.toBase
      ((Scheme.Modules.pullbackComp i₁ (pullback.fst (pullback.snd c t) pt)).app M)
  have base : V.eulerNumber M₁.toBase ((Scheme.Modules.pullback ψ).obj LL) = 1 :=
    (transfer LL).symm.trans (hLL₁ V)
  obtain ⟨ip, idiv⟩ := isInvertible_comap_sectionIdeal_pow_and_comap_I_of_isOpenImmersion
    R c U ε hεU t r D hDU pt M₁ i₁ W₁ hD hε
  obtain ⟨fp, rp, fd, rd⟩ := isFinite_and_finrank_subscheme_comap_sectionIdeal_pow_and_comap_I
    R c U ε hεU t r D pt M₁ i₁ hi₁ W₁ hW₁ hD hε
  have pos := ((isInvertible_sectionIdeal_of_range_subset c ε U hεU t).pow r).hasEulerDegree
    ψ M₁.toBase V ip fp rp
  have neg := (D.isInvertible_I_of_supportedIn U hDU).hasEulerDegree ψ M₁.toBase V idiv fd rd
  refine (transfer (LL ⊗ (sectionTwist c ε t r ⊗ D.idealModule))).trans
    ((Component.twistedEuler ψ M₁.toBase V pos neg hLL).trans ?_)
  rw [base]
  omega

end AlgebraicGeometry.RelPicard
