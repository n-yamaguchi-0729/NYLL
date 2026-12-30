/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import Nyll.JacobianVarieties.Picard.Representability.OpenChartOpenImmersionPicardZeroPresheafFibrewiseZeroLocus

import Nyll.SchemeTheory.Modules.Functoriality.PullbackSections
import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackLocalSection
import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.TwoAffineCoverFibreLinearEquivSectionsOf

import Nyll.JacobianVarieties.Picard.Divisors.RelativeDivisorEqPullbackTwistModuleIsoSupportedIn

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.SchemeTheory.CategoryTheory.OverTotalPresheaf
public import Nyll.SchemeTheory.LocalGeometry.LocalRepresentabilityULift
public import Nyll.AlgebraicCurves.Geometry.Schemes.Limits.AffineLimit
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.Representability.RelEffCartierDivFunctor
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDivRestrict
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.RelEffCartierDivTwist2
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.SchemeTheory.Modules.Invertible.Rigidify
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.InvertibleISupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.PullbackLineBundlePullbackIso
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.InvertibleRigidifyLineBundleTensorIdealModulePullbackIso
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.RigidifyLineBundleTensorIdealModulePullbackIsoPullback
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.SupportedInIEqMul
public import Nyll.JacobianVarieties.Picard.Divisors.RelativeDivisorSupportedInRigidifyIso
public import Nyll.JacobianVarieties.Picard.Divisors.RelativeDivisorEqPullbackRigidifyIso
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.OpensRangeSubsetIffSubsingletonH1Fibre
public import Nyll.JacobianVarieties.Picard.LineBundles.OpensRangeSubsetIffSupportZeroSchemeIdealSubset
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealIsoPullbackModuleComparison
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.SchemeTheory.Sheaves.IdealSheafComap
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealMulLeftCancel
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.ZeroSchemeIdealCompEq
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleComapZeroSchemeIdeal
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModuleMaps
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf

/-! # The polarized chart and its support condition -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra
open JacobianVarieties.Picard.Proofs.ZeroSupportOpen.AlgebraicGeometry.RelPicard.FinTransport

universe u

namespace AlgebraicGeometry.RelPicard

open SupportedChart

/-- Impose the support condition on the open where sections form a line. -/
theorem exists_openChart_of_polarisation_of_fibrewise_zeroScheme
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] [Flat c]
    (𝒱 : C.TwoAffineOpenCover)
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (g e ρ : ℕ) (hr : g + e = ρ)
    (E : RelEffCartierDiv c ρ (𝟙 (Spec (CommRingCat.of R)))) (hEU : E.SupportedIn U)
    (Y : Scheme.{u}) (y : Y ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType y] [CompactSpace Y]
    (Duniv : RelEffCartierDiv c g y) (hDunivU : Duniv.SupportedIn U)
    (huniv : ∀ ⦃T : Scheme.{u}⦄ (g' : T ⟶ Spec (CommRingCat.of R)) (D : RelEffCartierDiv c g g'),
      D.SupportedIn U →
        ∃! φ : {φ : T ⟶ Y // φ ≫ y = g'}, PullsBackOver Duniv φ.val φ.property D)
    (Dγ : RelEffCartierDiv c e (𝟙 (Spec (CommRingCat.of R))))
    (hDγ : Dγ.SupportedIn U)
    (hχ : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ Spec
      (CommRingCat.of R))
      (𝒲 : (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).TwoAffineOpenCover),
      (Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
          (fibreModule c (𝟙 _) x (E.lineBundle ⊗ Dγ.idealModule))).H0 : ℤ) -
        Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
          (fibreModule c (𝟙 _) x (E.lineBundle ⊗ Dγ.idealModule))).H1 = 1)
    (hsect : ∀ ⦃V : Scheme.{u}⦄ (u : V ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType u] (M :
      (pullback c u).Modules),
      Scheme.Modules.IsInvertible M →
      (∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ V) (𝒲 : (pullback (pullback.snd c u)
        s).TwoAffineOpenCover),
        Subsingleton (𝒲.sectionsOf (fibreAt c u s) (fibreModule c u s M)).H1 ∧
          Module.finrank k (𝒲.sectionsOf (fibreAt c u s) (fibreModule c u s M)).H0 = 1) →
      (∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ V)
        (σ : 𝟙_ (pullback c (x ≫ u)).Modules ⟶ (Scheme.Modules.pullback (mapOnProdOver c x
          rfl)).obj M), σ ≠ 0 →
        ∃ Dx : RelEffCartierDiv c g (x ≫ u), Dx.I = Scheme.Modules.zeroSchemeIdeal σ ∧
          Dx.SupportedIn U) →
      ∃ (D₀ : RelEffCartierDiv c g u) (N : V.Modules), Scheme.Modules.IsInvertible N ∧
        Nonempty (D₀.lineBundle ≅ M ⊗ (Scheme.Modules.pullback (pullback.snd c u)).obj N) ∧
        ∀ (d' : ℕ) (D' : RelEffCartierDiv c d' u) (N' : V.Modules), Scheme.Modules.IsInvertible N'
          → D'.SupportedIn U →
          Nonempty (D'.lineBundle ≅ M ⊗ (Scheme.Modules.pullback (pullback.snd c u)).obj N') → D'.I
            = D₀.I)
    (hZfibγ : ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
      (L : RigidifiedLineBundle c ε t), FibrewiseAlgEquivZero L →
      ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ T)
        (σ : 𝟙_ (pullback c (x ≫ t)).Modules ⟶ (Scheme.Modules.pullback (mapOnProdOver c x rfl)).obj
          (L.L ⊗ ((E.pullbackAlong t (Category.comp_id t)).lineBundle ⊗ (Dγ.pullbackAlong t
            (Category.comp_id t)).idealModule))), σ ≠ 0 →
        ((Scheme.Modules.zeroSchemeIdeal σ).support : Set ↥(pullback c (x ≫ t))) ⊆ ((pullback.fst c
          (x ≫ t)) ⁻¹ᵁ U : Set ↥(pullback c (x ≫ t))) →
        ∃ Dx : RelEffCartierDiv c g (x ≫ t), Dx.I = Scheme.Modules.zeroSchemeIdeal σ ∧
          Dx.SupportedIn U)
    (hH0one : ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ Spec (CommRingCat.of R)) (L : RigidifiedLineBundle c ε
      t), FibrewiseAlgEquivZero L →
      ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T) (𝒲 : (pullback (pullback.snd c t)
        s).TwoAffineOpenCover),
        Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s
          (L.L ⊗ ((E.pullbackAlong t (Category.comp_id t)).lineBundle ⊗ (Dγ.pullbackAlong t
            (Category.comp_id t)).idealModule)))).H1 →
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s
          (L.L ⊗ ((E.pullbackAlong t (Category.comp_id t)).lineBundle ⊗ (Dγ.pullbackAlong t
            (Category.comp_id t)).idealModule)))).H0 = 1)
    (havoid : ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
      (L : RigidifiedLineBundle c ε t), FibrewiseAlgEquivZero L →
      (∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ T)
        (σ : 𝟙_ (pullback c (x ≫ t)).Modules ⟶ (Scheme.Modules.pullback (mapOnProdOver c x rfl)).obj
          (L.L ⊗ ((E.pullbackAlong t (Category.comp_id t)).lineBundle ⊗ (Dγ.pullbackAlong t
            (Category.comp_id t)).idealModule))),
        σ ≠ 0 → ((Scheme.Modules.zeroSchemeIdeal σ).support : Set ↥(pullback c (x ≫ t))) ⊆
          ((pullback.fst c (x ≫ t)) ⁻¹ᵁ U : Set ↥(pullback c (x ≫ t)))) →
      ∀ (D₀ : RelEffCartierDiv c g t) (N : T.Modules), Scheme.Modules.IsInvertible N →
        Nonempty (D₀.lineBundle ≅
          (L.L ⊗ ((E.pullbackAlong t (Category.comp_id t)).lineBundle ⊗ (Dγ.pullbackAlong t
            (Category.comp_id t)).idealModule)) ⊗
            (Scheme.Modules.pullback (pullback.snd c t)).obj N) →
        D₀.SupportedIn U)
    (hcut : ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
      (D : RelEffCartierDiv c ρ t) (D₀ : RelEffCartierDiv c g t), D₀.SupportedIn U →
      D.I = D₀.I * (Dγ.pullbackAlong t (Category.comp_id t)).I →
      ∃ W : T.Opens, ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ T),
        Set.range ⇑s ⊆ (W : Set T) ↔
          IsAlgEquivZero (fibreAt c t s)
            ((Scheme.Modules.pullback (pullback.fst (pullback.snd c t) s)).obj
              (Scheme.Modules.rigidify (RelPicard.rigSection c t ε) (pullback.snd c t)
              (D.lineBundle ⊗ (E.pullbackAlong t (Category.comp_id t)).idealModule)))) :
    ∃ (X : Scheme.{u}) (f : uliftYoneda.{u + 1}.obj X ⟶ (relSubPicPresheaf c ε (algEquivZeroCut c
      ε)).overTotal),
      LocallyOfFiniteType (uliftYonedaEquiv f).1 ∧ CompactSpace X ∧
      (∃ j : X ⟶ Y, IsOpenImmersion j ∧ j ≫ y = (uliftYonedaEquiv f).1) ∧
      ∀ ⦃T : Scheme.{u}⦄ (x : uliftYoneda.{u + 1}.obj T ⟶ (relSubPicPresheaf c ε (algEquivZeroCut c
        ε)).overTotal),
        LocallyOfFiniteType (uliftYonedaEquiv x).1 →
        ∃ (U' : T.Opens) (φ : (↑U' : Scheme.{u}) ⟶ X),
          (∀ (L : RigidifiedLineBundle c ε (uliftYonedaEquiv x).1), Quotient.mk _ L =
            (uliftYonedaEquiv x).2.val →
            ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T),
              Set.range ⇑s ⊆ (U' : Set T) ↔
                (∀ (𝒲 : (pullback (pullback.snd c (uliftYonedaEquiv x).1) s).TwoAffineOpenCover),
                  Subsingleton (𝒲.sectionsOf (fibreAt c (uliftYonedaEquiv x).1 s) (fibreModule c
                    (uliftYonedaEquiv x).1 s
                    (L.L ⊗ ((E.pullbackAlong (uliftYonedaEquiv x).1 (Category.comp_id
                      _)).lineBundle ⊗
                      (Dγ.pullbackAlong (uliftYonedaEquiv x).1 (Category.comp_id
                        _)).idealModule)))).H1) ∧
                (∀ σ : 𝟙_ (pullback c (s ≫ (uliftYonedaEquiv x).1)).Modules ⟶
                    (Scheme.Modules.pullback (mapOnProdOver c s rfl)).obj
                      (L.L ⊗ ((E.pullbackAlong (uliftYonedaEquiv x).1 (Category.comp_id
                        _)).lineBundle ⊗
                        (Dγ.pullbackAlong (uliftYonedaEquiv x).1 (Category.comp_id
                          _)).idealModule)),
                  σ ≠ 0 → ((Scheme.Modules.zeroSchemeIdeal σ).support : Set ↥(pullback c (s ≫
                    (uliftYonedaEquiv x).1))) ⊆
                    ((pullback.fst c (s ≫ (uliftYonedaEquiv x).1)) ⁻¹ᵁ U : Set ↥(pullback c (s ≫
                      (uliftYonedaEquiv x).1))))) ∧
          uliftYoneda.{u + 1}.map φ ≫ f = uliftYoneda.{u + 1}.map U'.ι ≫ x ∧
          ∀ ⦃T' : Scheme.{u}⦄ (ψ : T' ⟶ T) (φ' : T' ⟶ X),
            LocallyOfFiniteType (ψ ≫ (uliftYonedaEquiv x).1) →
            uliftYoneda.{u + 1}.map φ' ≫ f = uliftYoneda.{u + 1}.map ψ ≫ x →
            ∃ χ : T' ⟶ ↑U', χ ≫ U'.ι = ψ ∧ χ ≫ φ = φ' := by
  subst ρ
  obtain ⟨DY, eq, inside⟩ := RelEffCartierDiv.exists_supportedIn_I_eq_mul_of_supportedIn U Duniv
    (Dγ.pullbackAlong y (Category.comp_id _)) hDunivU (hDγ.pullbackAlong _ _)
  obtain ⟨A, cut⟩ := hcut y DY Duniv hDunivU eq
  open RelEffCartierDiv in
  have line :=
    isInvertible_rigidify_lineBundle_tensor_idealModule_and_nonempty_pullback_iso_of_supportedIn
    c ε U E hEU DY inside
  let F : RigidifiedLineBundle c ε y :=
    ⟨Scheme.Modules.rigidify (rigSection c y ε) (pullback.snd c y)
      (DY.lineBundle ⊗ (E.pullbackAlong y (Category.comp_id _)).idealModule), line.1, line.2⟩
  let I := fun {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) => (E.pullbackAlong t (Category.comp_id _)).I
  have hi : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)), (I t).IsInvertible :=
    fun {_} t => (E.pullbackAlong t (Category.comp_id _)).isInvertible_I_of_supportedIn U
      (hEU.pullbackAlong _ _)
  let B := fun {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) => Dγ.pullbackAlong t (Category.comp_id t)
  have hb : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)), (B t).I.IsInvertible :=
    fun {_} t => (B t).isInvertible_I_of_supportedIn U (hDγ.pullbackAlong _ _)
  let M := fun {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (L : RigidifiedLineBundle c ε t) =>
    L.L ⊗ ((I t).invModule ⊗ (B t).idealModule)
  have inv : ∀ {T : Scheme.{u}} (t : T ⟶ Spec (.of R)) (L : RigidifiedLineBundle c ε t),
      Scheme.Modules.IsInvertible (M t L) := fun {_} t L =>
    L.isInvertible.tensor ((hi t).isInvertible_invModule.tensor (hb t).isInvertible_module)
  have comparison : ∀ {T V : Scheme.{u}} {t : T ⟶ Spec (.of R)} {v : V ⟶ Spec (.of R)}
      (ψ : SchemeHomOver v t) (L : RigidifiedLineBundle c ε t) (N : RigidifiedLineBundle c ε v),
      Nonempty (N.L ≅ (L.pullbackAlong ψ).L) →
      Nonempty (M v N ≅ (Scheme.Modules.pullback (baseChangeSnd c ψ)).obj (M t L)) := by
    rintro T V t v ψ L N ⟨i⟩
    obtain ⟨j⟩ :=
      RelEffCartierDiv.nonempty_pullback_lineBundle_pullbackAlong_iso_of_supportedIn R c U E hEU ψ
    exact ⟨(i ⊗ᵢ Iso.refl _) ≪≫ (SupportedChart.restrict ψ L Dγ (hb t) (hb v) j).some⟩
  let Q : Test c ε := fun {_} t L {_} _ s => Vanishes c t (M t L) s
  have qs : Stable Q := by
    intro T V t v ψ L N i k _ s
    exact SupportedChart.transport ψ (comparison ψ L N i).some s
  let P : Test c ε := fun {_} t L {_} _ s => Q t L s ∧ FinerAt c U t (M t L) s
  have stable : Stable P := by
    intro T V t v ψ L N i k _ s
    exact and_congr (qs ψ L N i s)
      (finerAt_transport c U t v ψ _ (inv t L) _ (comparison ψ L N i).some s)
  refine SupportedChart.chart P stable ?_ F ?_ A cut
  · intro T t _ L hL
    obtain ⟨W, hW⟩ :=
      exists_opens_range_subset_iff_forall_subsingleton_H1_fibre_of_twoAffineOpenCover
      R c 𝒱 t (M t L) (inv t L)
    change Locus Q L W at hW
    let v := W.ι ≫ t
    let j : SchemeHomOver v t := ⟨W.ι, rfl⟩
    let N := L.pullbackAlong j
    have hv : AllFibres Q N := hW.restrict qs
    obtain ⟨Z, hZ⟩ :=
      exists_opens_range_subset_iff_forall_support_zeroSchemeIdeal_subset_of_forall_fibre
        R c 𝒱 U v (M v N) (inv v N) (fun k _ s H =>
          ⟨hv k s H, hH0one v N (hL.pullback j) k s H (hv k s H)⟩)
    refine ⟨W.ι ''ᵁ Z, ?_⟩
    intro k _ s
    by_cases hs : Set.range ⇑s ⊆ (W : Set T)
    · let a := IsOpenImmersion.lift W.ι s (by rwa [Scheme.Opens.range_ι])
      have fac : a ≫ W.ι = s := IsOpenImmersion.lift_fac _ _ _
      have e : P v N a ↔ P t L s := by
        rw [← fac]
        exact stable j L N ⟨Iso.refl _⟩ a
      refine Iff.trans ?_ e
      have ranges : Set.range ⇑s ⊆ (W.ι ''ᵁ Z : Set T) ↔ Set.range ⇑a ⊆ (Z : Set W) := by
        rw [← fac, Set.range_subset_iff, Set.range_subset_iff]
        exact forall_congr' fun x => Scheme.Hom.apply_mem_image_iff W.ι (x := a x)
      exact ranges.trans ((hZ k a).trans ⟨fun z => ⟨hv k a, z⟩, fun z => z.2⟩)
    exact ⟨fun h => (hs (h.trans (Scheme.Opens.ι_image_le W Z))).elim,
      fun h => (hs ((hW k s).mpr h.1)).elim⟩
  intro T t _ L hL all
  obtain ⟨Z, N, hn, iso, unique⟩ := hsect t (M t L) (inv t L)
    (fun k _ s W => ⟨(all k s).1 W, hH0one t L hL k s W ((all k s).1 W)⟩)
    (fun k _ _ x σ nz => hZfibγ t L hL k x σ nz ((all k x).2 σ nz))
  open RelEffCartierDiv in
  exact SupportedChart.classify U Duniv hDunivU huniv DY Dγ eq F L (hi t) (hb t)
    (fun ψ =>
      nonempty_rigidify_lineBundle_tensor_idealModule_pullbackAlong_iso_pullback_of_supportedIn
      c ε U E hEU ψ DY inside)
    Z (havoid t L hL (fun k _ _ x => (all k x).2) Z N hn iso) N hn iso unique

end AlgebraicGeometry.RelPicard
