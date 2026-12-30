/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

import StacksFrontier.AlgebraicGeometry.Scheme.IdealSheafComapMul
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Models.Construction.Basic
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivSum
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOfH0
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.IEqProdKerGraphAlgClosed
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalenceEulerCharSectionsOfTensorEq
public import Nyll.AlgebraicCurves.Models.Charts.IsAffineOpenSupEqTop
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.AlgebraicCurves.Models.Charts.IsAffineOpenMemFinset
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFinrankH1SectionsOfUnitEqFinrankH0EqOne
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.RelativeDivisorIEqZeroSchemeIdealEulerCharEq
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId
public import Nyll.AlgebraicCurves.Models.FunctionFields.CurveRingEquivFunctionField
public import Nyll.AlgebraicCurves.Models.FinrankH0SectionsOfInvModuleProdKerTensorModuleProdKerEqEll
public import Nyll.AlgebraicCurves.Geometry.Schemes.Sections.SubsingletonH1FinrankH0SectionsOfTensorInvModulePowKer
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.LocalSections.RROpensInjectiveMemEllSubSumSingleEqOne
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPullbackInvModuleIso
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI

import Nyll.AlgebraicCurves.Models.Construction.Transport
import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealMulModuleIsoTensor

/-!
# Independent point conditions on a degree r linear system

Work with an arbitrary representative of the class of the twisted bundle.
The choice of an effective representative is unnecessary. Its degree follows
from the Euler characteristic and its section spaces are measured by ell.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicCurve

universe u

namespace AlgebraicGeometry.RelPicard

theorem exists_injective_forall_subsingleton_H1_sectionsOf_tensor_of_isAlgEquivZero_of_lt_card
    (K : Type u) [Field K] [IsAlgClosed K] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of K))
    [IsIntegral X] [IsProper x] [SmoothOfRelativeDimension 1 x]
    (g : ℕ)
    (hg : ∀ (L : Type u) [Field L] [Algebra K L] (M : CurveModel K L) (e : M.C ≅ X)
      (_ : e.hom ≫ x = M.toBase) (Kc : Divisor K L) (g' : ℕ),
      (∀ D : Divisor K L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g)
    {F : Type u} [Field F] [Algebra K F] (M : CurveModel K F) (e : M.C ≅ X) (he : e.hom ≫ x =
      M.toBase)
    (Kc : Divisor K F) (hRR : ∀ D : Divisor K F, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1
      - g)
    (p : Spec (CommRingCat.of K) ⟶ X) (hp : p ≫ x = 𝟙 _)
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) (h0 : IsAlgEquivZero x L)
    (r : ℕ) (hr : 2 * g ≤ r + 1)
    {ι : Type u} [Fintype ι]
    (B : ι → Finset {q : Spec (CommRingCat.of K) ⟶ X // q ≫ x = 𝟙 _})
    (hdisj : ∀ i i', i ≠ i' → Disjoint (B i) (B i'))
    {b : ℕ} (hb1 : 1 ≤ b) (hb : ∀ i, (B i).card ≤ b)
    (hcard : r * b ^ (r - g) + (r - g) < Fintype.card ι)
    (hχ : ∀ (v : Fin (r - g) → {q : Spec (CommRingCat.of K) ⟶ X // q ≫ x = 𝟙 _}) (𝒱 :
      X.TwoAffineOpenCover),
      (Module.finrank K (𝒱.sectionsOf x (((p.ker) ^ r).invModule ⊗ (∏ j,
        (v j).val.ker).module)).H0 :
        ℤ) -
        Module.finrank K (𝒱.sectionsOf x (((p.ker) ^ r).invModule ⊗ (∏ j, (v j).val.ker).module)).H1
          = 1) :
    ∃ a : Fin (r - g) → ι, Function.Injective a ∧
      ∀ v : Fin (r - g) → {q : Spec (CommRingCat.of K) ⟶ X // q ≫ x = 𝟙 _}, (∀ j, v j ∈ B (a j)) →
        ∀ 𝒱 : X.TwoAffineOpenCover,
          Subsingleton (𝒱.sectionsOf x (L ⊗ (((p.ker) ^ r).invModule ⊗ (∏ j, (v
            j).val.ker).module))).H1 := by
  classical
  let Y := M.transport x e he
  have : IsCurveOver K F :=
    isCurveOver_of_ringEquiv_functionField_of_isIntegral_of_smoothOfRelativeDimension_one
      x Y.ffEquiv Y.ffEquiv_algebraMap
  obtain ⟨cl, iso, tensor, _, point, cohom⟩ := Y.exists_divisorClassMap
  let A := (p.ker ^ r).invModule
  have pole : Scheme.Modules.IsInvertible A :=
    ((Scheme.Hom.isInvertible_ker_of_comp_eq_id p hp).pow r).isInvertible_invModule
  obtain ⟨D, hD⟩ := QuotientAddGroup.mk_surjective (cl (L ⊗ A))
  have degree : Divisor.degree D = r := by
    obtain ⟨U, V, hu, hv, inter, cover⟩ := exists_isAffineOpen_sup_eq_top x
      (exists_isAffineOpen_forall_mem_of_finset x)
    let W : X.TwoAffineOpenCover := ⟨U, V, hu, hv, cover, inter⟩
    obtain ⟨vanish, dim⟩ :=
      subsingleton_H1_and_finrank_H0_sectionsOf_tensor_invModule_pow_ker_of_isAlgEquivZero
        K x g hg p hp L hL h0 r hr W
    obtain ⟨genus, constants⟩ :=
      Scheme.TwoAffineOpenCover.finrank_H1_sectionsOf_unit_eq_and_finrank_H0_eq_one K x g hg W
    have h := (cohom W _ (hL.tensor pole) D hD).2.2.2
    have zero : Module.finrank K (W.sectionsOf x (L ⊗ A)).H1 = 0 :=
      Module.finrank_zero_of_subsingleton
    rw [← h]
    change (Module.finrank K (W.sectionsOf x (L ⊗ A)).H0 : ℤ) -
      Module.finrank K (W.sectionsOf x (L ⊗ A)).H1 -
      ((Module.finrank K (W.sectionsOf x (𝟙_ _)).H0 : ℤ) -
        Module.finrank K (W.sectionsOf x (𝟙_ _)).H1) = r
    rw [zero, show Module.finrank K (W.sectionsOf x (𝟙_ _)).H1 = g from genus,
      show Module.finrank K (W.sectionsOf x (𝟙_ _)).H0 = 1 from constants,
        show Module.finrank K (W.sectionsOf x (L ⊗ A)).H0 =
      r + 1 - g from dim]
    omega
  let places := fun i => (B i).image Y.pointEquivPlace
  obtain ⟨a, inj, good⟩ :=
    RROpens.exists_injective_forall_forall_mem_ell_sub_sum_single_eq_one_of_lt_card
      hRR hr (fun _ : Fin 1 => D) (fun _ => degree) places
      (fun _ w _ => IsCurveOver.deg_eq_one_of_isAlgClosed w)
      (fun i j hij => (Finset.disjoint_image Y.pointEquivPlace.injective).mpr (hdisj i j hij))
      hb1 (fun i => Finset.card_image_le.trans (hb i)) (by rwa [one_mul])
  refine ⟨a, inj, ?_⟩
  intro v hv W
  let Q := fun j => Finsupp.single (Y.pointEquivPlace (v j)) (1 : ℤ)
  let J := fun j => (v j).val.ker
  have prime (j) : (J j).IsInvertible := Scheme.Hom.isInvertible_ker_of_comp_eq_id _ (v j).property
  have prod (s : Finset (Fin (r - g))) : (∏ j ∈ s, J j).IsInvertible :=
    (Scheme.IdealSheafData.invertibleSubmonoid X).prod_mem fun j _ => prime j
  have mul (I H : X.IdealSheafData) (hi : I.IsInvertible) (hh : H.IsInvertible) :
      cl (I * H).module = cl I.module + cl H.module :=
    (iso _ _ (hi.mul hh).isInvertible_module (hi.nonempty_mul_module_iso_tensor hh)).trans
      (tensor _ _ hi.isInvertible_module hh.isInvertible_module)
  have neg (s : Finset (Fin (r - g))) :
      cl (∏ j ∈ s, J j).module = -QuotientAddGroup.mk (∑ j ∈ s, Q j) := by
    induction s using Finset.induction_on with
    | empty =>
      have i : (1 : X.IdealSheafData).IsInvertible := Scheme.IdealSheafData.isInvertible_top
      have cancel := mul 1 1 i i
      rw [one_mul] at cancel
      rw [Finset.prod_empty, Finset.sum_empty, QuotientAddGroup.mk_zero, neg_zero]
      exact add_left_cancel (cancel.symm.trans (add_zero _).symm)
    | @insert j s h ih =>
      have one : cl (J j).module = -QuotientAddGroup.mk (Q j) := by
        simpa only [J, Q, pow_one, one_smul] using! (point (v j) 1).2
      rw [Finset.prod_insert h, mul _ _ (prime j) (prod s), one, ih,
        Finset.sum_insert h, QuotientAddGroup.mk_add, neg_add]
  have twist := pole.tensor (prod Finset.univ).isInvertible_module
  have eq : QuotientAddGroup.mk (D - ∑ j, Q j) = cl (L ⊗ (A ⊗ (∏ j, J j).module)) := by
    erw [QuotientAddGroup.mk_sub, hD, tensor _ _ hL pole, tensor _ _ hL twist,
      tensor _ _ pole (prod Finset.univ).isInvertible_module, neg, sub_eq_add_neg, add_assoc]
  obtain ⟨_, finite, rank, _⟩ := cohom W _ (hL.tensor twist) _ eq
  have one := rank.trans (good 0 (fun j => Y.pointEquivPlace (v j))
    (fun j => Finset.mem_image_of_mem _ (hv j)))
  have chi := (h0.eulerChar_sectionsOf_tensor_eq x W L _ hL twist).trans (hχ v W)
  have zero : Module.finrank K
    (W.sectionsOf x (L ⊗ (A ⊗ (∏ j, J j).module))).H1 = 0 := by
      change Module.finrank K (W.sectionsOf x (L ⊗ (A ⊗ (∏ j, J j).module))).H0 = 1 at one
      rw [one] at chi
      omega
  change Module.Finite K (W.sectionsOf x (L ⊗ (A ⊗ (∏ j, J j).module))).H1 at finite
  have result := Module.finrank_zero_iff.mp zero
  exact result

end AlgebraicGeometry.RelPicard
