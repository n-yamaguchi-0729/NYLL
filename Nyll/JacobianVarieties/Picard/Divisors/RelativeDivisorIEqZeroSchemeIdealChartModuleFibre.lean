/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.Tactic.Linarith
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.ChartSections
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Rational.Infinity
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.InvertibleIdealEulerCharSectionsOfTensorInvModuleEq
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalenceIffEulerCharSectionsOfEq
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomFiniteFinrankSubschemeIotaKerPow
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleIsoEvAppTensorUnit
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.RelativeDivisorIEqZeroSchemeIdealEulerCharEq
public import Nyll.AlgebraicCurves.Geometry.Picard.Rigidification.InvertibleSectionIdeal
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.InvertibleISupportedIn
public import Nyll.JacobianVarieties.Picard.Cohomology.PullbackSectionTwistIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealIsoPullbackModuleComparison
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModuleMaps
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.RelativeDivisorIEqZeroSchemeIdealEulerCharEqSmoothFibre

import Nyll.JacobianVarieties.Picard.Cohomology.FibreTwistIdealEulerCharacteristic
import Nyll.AlgebraicCurves.RelativeDivisors.Support.SourceOpenRestriction
import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineOpenCoverPreimage

/-!
# Degree of a chart section on a smooth fibre

Compute both contributions to the degree on the actual test fibre. The
Euler degree of the marked graph contributes the pole order, and the
Cartier ideal subtracts the degree of the fixed divisor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra

universe u

namespace AlgebraicGeometry.RelPicard

private theorem dimensionOnFibre {C S T : Scheme.{u}} (c : C ⟶ S) (U : C.Opens)
    [SmoothOfRelativeDimension 1 (U.ι ≫ c)] (x : T ⟶ S)
    (inside : Set.range (pullback.fst c x) ⊆ (U : Set C)) :
    SmoothOfRelativeDimension 1 (pullback.snd c x) := by
  let j := RelEffCartierDiv.openProdMap c U x
  have : IsIso j := by
    apply isIso_of_isOpenImmersion_of_opensRange_eq_top
    apply top_unique
    intro z _
    change z ∈ Set.range (RelEffCartierDiv.openProdMap c U x)
    rw [RelEffCartierDiv.range_openProdMap]
    exact inside ⟨z, rfl⟩
  have eq : pullback.snd c x = inv j ≫ pullback.snd (U.ι ≫ c) x :=
    (IsIso.inv_hom_id_assoc j _).symm.trans
      (congrArg (inv j ≫ ·) (RelEffCartierDiv.openProdMap_snd c U x))
  rw [eq]
  have := SmoothOfRelativeDimension.pullback_snd 1 (U.ι ≫ c) x
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) _)

theorem exists_relEffCartierDiv_I_eq_zeroSchemeIdeal_chartModule_fibre_of_smooth
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] [Flat c] (𝒱 : C.TwoAffineOpenCover) (U : C.Opens) [SmoothOfRelativeDimension 1
      (U.ι ≫ c)]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (hεU : Set.range ε.val ⊆ (U : Set C))
    (g e r : ℕ) (hr : g + e = r)
    (Dγ : RelEffCartierDiv c e (𝟙 (Spec (CommRingCat.of R)))) (hDγU : Dγ.SupportedIn U)
    (hgoodU : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ Spec
      (CommRingCat.of R)),
      Smooth (pullback.snd c x) → Set.range (pullback.fst c x).base ⊆ (U : Set C))
    (hgoodirr : ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ Spec
      (CommRingCat.of R)),
      Smooth (pullback.snd c x) → GeometricallyIrreducible (pullback.snd c x))
    (hgred : ∀ (k : Type u) [Field k] [IsAlgClosed k]
      (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)), IsReduced (pullback c x))
    :
    ∀ ⦃T : Scheme.{u}⦄ (t : T ⟶ Spec (CommRingCat.of R)) [LocallyOfFiniteType t]
      (L : RigidifiedLineBundle c ε t), FibrewiseAlgEquivZero L →
      ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : Spec (CommRingCat.of k) ⟶ T), Smooth
        (pullback.snd c (x ≫ t)) →
        ∀
        (σ : 𝟙_ (pullback c (x ≫ t)).Modules ⟶ (Scheme.Modules.pullback (mapOnProdOver c x rfl)).obj
          (L.L ⊗ (sectionTwist c ε t r ⊗ (Dγ.pullbackAlong t (Category.comp_id t)).idealModule))),
            σ ≠ 0 →
        ∃ Dx : RelEffCartierDiv c g (x ≫ t), Dx.I = Scheme.Modules.zeroSchemeIdeal σ ∧
          Dx.SupportedIn U := by
  intro T t _ L hL k _ _ x smooth σ nonzero
  let b := x ≫ t
  let q := pullback.snd c b
  let m := mapOnProdOver c x (g' := t) rfl
  let D := Dγ.pullbackAlong t (Category.comp_id _)
  have inside := hgoodU k b smooth
  have : SmoothOfRelativeDimension 1 (pullback.snd c b) := dimensionOnFibre c U b inside
  have : GeometricallyIrreducible (pullback.snd c b) := hgoodirr k b smooth
  have : IsIntegral (pullback c b) :=
    (isIntegral_iff_irreducibleSpace_and_isReduced (X := pullback c b)).mpr
    ⟨GeometricallyIrreducible.irreducibleSpace_of_subsingleton (f := q), hgred k b⟩
  have : IsAffineHom (pullback.fst c b) :=
    isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback c b).flip
      inferInstance
  let V := 𝒱.preimage (pullback.fst c b)
  have square := isPullback_mapOnProdOver c x (g' := t) rfl
  have zero : IsAlgEquivZero q ((Scheme.Modules.pullback m).obj L.L) := by
    refine IsAlgEquivZero.of_iso ?_ ((hL k x).pullback square.isoPullback.hom
      square.isoPullback_hom_snd)
    exact (Scheme.Modules.pullbackAlongFactorizationIso m _ _ square.isoPullback_hom_fst L.L).symm
  have baseDegree : V.eulerNumber q ((Scheme.Modules.pullback m).obj L.L) =
      V.eulerNumber q (𝟙_ _) :=
    (isAlgEquivZero_iff_eulerChar_sectionsOf_eq k q _ (L.isInvertible.pullback m) V).mp zero
  have pole := (isInvertible_sectionIdeal_of_range_subset c ε U hεU t).pow r
  have identity : (sectionIdeal c ε t ^ r).comap m = sectionIdeal c ε b ^ r :=
    (Stacks.IdealSheaf.comap_pow _ _ _).trans (congrArg (· ^ r)
      (sectionIdeal_comap c ε (⟨x, rfl⟩ : SchemeHomOver b t)))
  obtain ⟨fin, rank, _, _⟩ := Scheme.Hom.isFinite_and_finrank_subschemeIota_ker_pow_of_comp_eq_id
    (rigSection c b ε) (show rigSection c b ε ≫ q = 𝟙 _ from pullback.lift_snd _ _ _) r
  have pos := pole.hasEulerDegree m q V (d := r)
    (by rw [identity]; exact (isInvertible_sectionIdeal_of_range_subset c ε U hεU b).pow r)
    (by rw [identity]; exact fin) (by rw [identity]; exact rank)
  have support : D.SupportedIn U := hDγU.pullbackAlong _ _
  have fixed := D.isInvertible_I_of_supportedIn U support
  let Dx := D.pullbackAlong x rfl
  have neg := fixed.hasEulerDegree m q V
    (Dx.isInvertible_I_of_supportedIn U (support.pullbackAlong _ _)) Dx.isFinite Dx.finrank_eq
  have degree := Component.twistedEuler m q V pos neg L.isInvertible
  rw [baseDegree] at degree
  have line := (L.isInvertible.tensor
    (pole.isInvertible_invModule.tensor fixed.isInvertible_module)).pullback m
  obtain ⟨A, eq, _⟩ := RelEffCartierDiv.exists_I_eq_zeroSchemeIdeal_of_eulerChar_eq_of_smooth_fibre
    b line σ nonzero V g (degree.trans
      (by unfold Scheme.TwoAffineOpenCover.eulerNumber; unfold q; omega))
  exact ⟨A, eq, fun z _ => inside ⟨z, rfl⟩⟩

end AlgebraicGeometry.RelPicard
