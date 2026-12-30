/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.SchemeTheory.Modules.LocallyFreeOfRank
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.SchemeTheory.Modules.Invertible.Invertible
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.IEqZeroSchemeIdealSupportedIn
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleComapZeroSchemeIdeal
public import Nyll.SchemeTheory.Modules.Invertible.Field
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleIsoEvAppTensorUnit
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackSectionTransposeSectionEqZeroIff
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleDual
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.ZeroSchemeIdealCompEq
public import Nyll.JacobianVarieties.Picard.Divisors.RelativeDivisorIEqLineBundleIsoTensorPullbackSupportedIn
public import Nyll.AlgebraicCurves.Geometry.Picard.Divisors.EvaluationSection
public import Nyll.JacobianVarieties.Generalized.EmptyModulus

/-! # Fibrewise support of a divisor representing a line bundle -/

public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

namespace AlgebraicGeometry.RelPicard

theorem exists_relEffCartierDiv_lineBundle_iso_of_forall_fibre_of_supportedIn
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] [Flat c]
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)] (g : ℕ)
    (hpush : ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
      (F : (pullback c t).Modules), Scheme.Modules.IsInvertible F → ∀ (n : ℕ),
      (∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T) (𝒲 : (pullback (pullback.snd c t)
        s).TwoAffineOpenCover),
        Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H1 ∧
          Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H0 = n) →
      Scheme.Modules.IsLocallyFreeOfRank n ((Scheme.Modules.pushforward (pullback.snd c t)).obj F))
    (hcounit : ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
      (F : (pullback c t).Modules), Scheme.Modules.IsInvertible F →
      (∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T) (𝒲 : (pullback (pullback.snd c t)
        s).TwoAffineOpenCover),
        Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H1 ∧
          Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H0 = 1) →
      ∀ {k : Type u} [Field k] (x : Spec (CommRingCat.of k) ⟶ T),
        (Scheme.Modules.pullback (mapOnProdOver c x rfl)).map
          ((Scheme.Modules.pullbackPushforwardAdjunction (pullback.snd c t)).counit.app F) ≠ 0)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
    (M : (pullback c t).Modules) (hM : Scheme.Modules.IsInvertible M)
    (hfib : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s M)).H0 = 1)
    (hZfib : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ T)
      (σ : 𝟙_ (pullback c (x ≫ t)).Modules ⟶ (Scheme.Modules.pullback (mapOnProdOver c x rfl)).obj
        M), σ ≠ 0 →
      ∃ Dx : RelEffCartierDiv c g (x ≫ t), Dx.I = Scheme.Modules.zeroSchemeIdeal σ ∧ Dx.SupportedIn
        U) :
    ∃ (D : RelEffCartierDiv c g t) (N : T.Modules), Scheme.Modules.IsInvertible N ∧
      Nonempty (D.lineBundle ≅ M ⊗ (Scheme.Modules.pullback (pullback.snd c t)).obj N) ∧
      ∀ (d' : ℕ) (D' : RelEffCartierDiv c d' t) (N' : T.Modules), Scheme.Modules.IsInvertible N' →
        D'.SupportedIn U →
        Nonempty (D'.lineBundle ≅ M ⊗ (Scheme.Modules.pullback (pullback.snd c t)).obj N') → D'.I =
          D.I := by
  obtain ⟨N, L, hn, hl, ⟨shift⟩, s, test⟩ :=
    evaluationSection c t hM (hpush t M hM 1 hfib) (hcounit t M hM hfib)
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian t
  obtain ⟨D, _, supported, iso, _⟩ := RelEffCartierDiv.exists_I_eq_zeroSchemeIdeal_of_supportedIn
    (f := c) U (g := t) hl s g (by
      intro k _ _ x
      obtain ⟨σ, nonzero, ideal⟩ := test x
      obtain ⟨E, zero, inside⟩ := hZfib k x σ nonzero
      exact ⟨E, zero.trans ideal, inside⟩)
  let presentation := iso.symm ≪≫ shift
  refine ⟨D, N, hn, ⟨presentation⟩, ?_⟩
  rintro d E P hp inside ⟨e⟩
  refine relEffCartierDiv_I_eq_of_lineBundle_iso_tensor_pullback_of_supportedIn
    R c U hpush t M hM hfib ?_ E D inside supported P N hp hn e presentation
  intro z
  let x := T.fromSpecResidueField z
  have points : Nonempty ↥(pullback c (x ≫ t)) := by
    by_contra empty
    have hempty : IsEmpty ↥(pullback c (x ≫ t)) := not_nonempty_iff.mp empty
    exact hcounit t M hM hfib x (@GeneralizedJacobian.EmptyModulus.module_hom_eq _ hempty _ _ _ _)
  obtain ⟨w⟩ := points
  refine ⟨mapOnProdOver c x (rfl : x ≫ t = _) w, ?_⟩
  change (mapOnProdOver c x (rfl : x ≫ t = _) ≫ pullback.snd c t) w = z
  rw [mapOnProdOver_snd, Scheme.Hom.comp_apply]
  exact Scheme.fromSpecResidueField_apply z _

end AlgebraicGeometry.RelPicard
