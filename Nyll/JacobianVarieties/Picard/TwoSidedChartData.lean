/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.RelEffCartierDiv
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.RelEffCartierDivSupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivSum
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.AlgebraicCurves.Geometry.Picard.Cohomology.ChartSections
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.RelativeDivisors.PointSums.RelEffCartierDivOfPoint
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveBase
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveSectionsInjectiveCompFstEqComp
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.IEqProdKerGraphSupportedIn
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.SupportedInIEqMul

/-!
# Two-sided charts for a split family

An index specifies two lists of sections. Construct the divisor directly at that
index, so only one simultaneous choice of divisors is needed.
-/

@[expose] public section

section ProofImplementation

namespace JacobianVarieties.Picard.Proofs.TwoSidedChartData

universe u


open _root_.CategoryTheory
open _root_.CategoryTheory.Limits
open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.RelPicard
open _root_.NeronModelInfra
open _root_.CategoryTheory.MonoidalCategory
open _root_.AlgebraicGeometry.SmoothProperCurve
open _root_.TensorProduct


noncomputable section

namespace AlgebraicGeometry

export _root_.AlgebraicGeometry (
  SmoothOfRelativeDimension
  Scheme.Hom
  Spec
  Spec.map
  Scheme
  pullbackRestrictIsoRestrict_inv_fst_assoc
  Scheme.Hom.comp_base
  IsClosedImmersion
  IsSeparated
  smoothOfRelativeDimension_isStableUnderBaseChange
  pullbackRestrictIsoRestrict
  RelEffCartierDiv
  prodKerGraph
  SmoothProperCurve.exists_sections_injective_comp_fst_eq_comp_of_tensorProduct_algEquiv_pi
  RelEffCartierDiv.exists_I_eq_prodKerGraph_and_supportedIn
  RelEffCartierDiv.exists_supportedIn_I_eq_mul_of_supportedIn)

namespace RelPicard
namespace N14ChartData

open _root_.AlgebraicGeometry.RelPicard
open _root_.AlgebraicGeometry


theorem smoothOfRelativeDimension_one_preimage_ι_comp_snd {R : Type u} [CommRing R] {C : Scheme.{u}}
    (c : C ⟶ Spec (CommRingCat.of R)) (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    {Y : Scheme.{u}} (s : Y ⟶ Spec (CommRingCat.of R)) :
    SmoothOfRelativeDimension 1 ((pullback.fst c s ⁻¹ᵁ U).ι ≫ pullback.snd c s) := by
  let j := (pullbackRestrictIsoRestrict (pullback.fst c s) U).inv ≫
    (pullbackSymmetry (pullback.fst c s) U.ι).hom ≫ (pullbackRightPullbackFstIso c s U.ι).hom
  have hj : j ≫ pullback.snd (U.ι ≫ c) s =
      (pullback.fst c s ⁻¹ᵁ U).ι ≫ pullback.snd c s := by
    unfold j
    rw [Category.assoc, Category.assoc, pullbackRightPullbackFstIso_hom_snd,
      pullbackSymmetry_hom_comp_snd_assoc, pullbackRestrictIsoRestrict_inv_fst_assoc]
  rw [← hj]
  have := SmoothOfRelativeDimension.pullback_snd 1 (U.ι ≫ c) s
  exact smoothOfRelativeDimension_comp 0 1 j (pullback.snd (U.ι ≫ c) s)

/-- Regard the same relative effective Cartier divisor at an equal degree. -/
def castDeg {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} {T : Scheme.{u}} {g : T ⟶ S} {r s : ℕ} (h : r = s)
    (D : RelEffCartierDiv f r g) : RelEffCartierDiv f s g where
  I := D.I
  isFinite := D.isFinite
  flat := D.flat
  locallyOfFinitePresentation := D.locallyOfFinitePresentation
  finrank_eq t := Eq.trans (D.finrank_eq t) h

@[scoped simp] theorem castDeg_I {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} {T : Scheme.{u}} {g : T ⟶ S}
    {r s : ℕ} (h : r = s)
    (D : RelEffCartierDiv f r g) : (castDeg h D).I = D.I := rfl

theorem castDeg_supportedIn {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} {T : Scheme.{u}} {g : T ⟶ S} {r s : ℕ}
    (h : r = s)
    (D : RelEffCartierDiv f r g) {U : 𝒞.Opens} (hD : D.SupportedIn U) :
        (castDeg h D).SupportedIn U := hD

/-- Choices of disjoint-side section indices and a root in every split algebra. -/
abbrev ChartIdx (e M M' : ℕ) (deg : Fin M → ℕ) (deg' : Fin M' → ℕ) : Type :=
  Σ p : {p : Fin (e + 1) × Fin (e + 1) // (p.1 : ℕ) + p.2 = e},
    {a : Fin p.val.1 → Fin M // Function.Injective a} ×
    {a' : Fin p.val.2 → Fin M' // Function.Injective a'} ×
      (∀ i, Fin (deg i)) × (∀ i, Fin (deg' i))

scoped instance (e M M' : ℕ) (deg : Fin M → ℕ) (deg' : Fin M' → ℕ) :
    Finite (ULift.{u} (ChartIdx e M M' deg deg')) := by
  classical
  infer_instance

theorem range_subset_preimage_of_comp_eq {X C T Y : Scheme.{u}} (s : T ⟶ X) (p : X ⟶ C) (y : T ⟶ Y)
    (z : Y ⟶ C)
    (h : s ≫ p = y ≫ z) (U : C.Opens) (hzU : Set.range z.base ⊆ (U : Set C)) :
    Set.range s.base ⊆ ((p ⁻¹ᵁ U : X.Opens) : Set X) := by
  apply Set.range_subset_iff.mpr
  intro t
  change (s ≫ p).base t ∈ U
  rw [h]
  exact hzU ⟨y.base t, rfl⟩

private theorem divisorOfLists {X S : Scheme.{u}} {f : X ⟶ S} [IsSeparated f]
    (V : X.Opens) [SmoothOfRelativeDimension 1 (V.ι ≫ f)]
    {r s e : ℕ} (degree : r + s = e)
    (l : Fin r → SchemeHomOver (𝟙 S) f) (d : Fin s → SchemeHomOver (𝟙 S) f)
    (hl : ∀ j, Set.range (l j).val.base ⊆ (V : Set X))
    (hd : ∀ j, Set.range (d j).val.base ⊆ (V : Set X)) :
    ∃ D : RelEffCartierDiv f e (𝟙 S), D.SupportedIn V ∧
      D.I = prodKerGraph f (fun j => (l j).val) (fun j => (l j).property) *
        prodKerGraph f (fun j => (d j).val) (fun j => (d j).property) := by
  obtain ⟨L, lI, lV⟩ := RelEffCartierDiv.exists_I_eq_prodKerGraph_and_supportedIn V
    (fun j => (l j).val) (fun j => (l j).property) hl
  obtain ⟨H, hI, hV⟩ := RelEffCartierDiv.exists_I_eq_prodKerGraph_and_supportedIn V
    (fun j => (d j).val) (fun j => (d j).property) hd
  obtain ⟨D, eq, loc⟩ := RelEffCartierDiv.exists_supportedIn_I_eq_mul_of_supportedIn V L H lV hV
  exact ⟨castDeg degree D, castDeg_supportedIn degree D loc, eq.trans (congrArg₂ (· * ·) lI hI)⟩

end AlgebraicGeometry.RelPicard.N14ChartData

open AlgebraicGeometry.RelPicard.N14ChartData in
theorem _root_.AlgebraicGeometry.RelPicard.exists_twoSidedChartData
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsSeparated c]
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (A : Type u) [CommRing A] [Algebra R A] [Nontrivial A]
    {M M' : ℕ} (B : Fin M → Type u) [∀ i, CommRing (B i)] [∀ i, Algebra R (B i)]
    (B' : Fin M' → Type u) [∀ i, CommRing (B' i)] [∀ i, Algebra R (B' i)]
    (deg : Fin M → ℕ) (φ : ∀ i, TensorProduct R A (B i) ≃ₐ[A] (Fin (deg i) → A))
    (deg' : Fin M' → ℕ) (φ' : ∀ i, TensorProduct R A (B' i) ≃ₐ[A] (Fin (deg' i) → A))
    (z : ∀ i, Spec (CommRingCat.of (B i)) ⟶ C) [∀ i, IsClosedImmersion (z i)]
    (z' : ∀ i, Spec (CommRingCat.of (B' i)) ⟶ C) [∀ i, IsClosedImmersion (z' i)]
    (hz : ∀ i, z i ≫ c = Spec.map (CommRingCat.ofHom (algebraMap R (B i))))
    (hz' : ∀ i, z' i ≫ c = Spec.map (CommRingCat.ofHom (algebraMap R (B' i))))
    (hzU : ∀ i, Set.range (z i).base ⊆ (U : Set C))
    (hz'U : ∀ i, Set.range (z' i).base ⊆ (U : Set C))
    (e : ℕ) :
    ∃ (σ : ∀ i, Fin (deg i) → SchemeHomOver (𝟙 (Spec (CommRingCat.of A))) (baseChange R c A))
      (σ' : ∀ i, Fin (deg' i) → SchemeHomOver (𝟙 (Spec (CommRingCat.of A))) (baseChange R c A))
      (_ : ∀ i, Function.Injective (σ i)) (_ : ∀ i, Function.Injective (σ' i))
      (_ : ∀ i m, ∃ y : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (B i)),
        (σ i m).val ≫ pullback.fst c (specMap R A) = y ≫ z i)
      (_ : ∀ i m, ∃ y : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (B' i)),
        (σ' i m).val ≫ pullback.fst c (specMap R A) = y ≫ z' i)
      (ι : Type u) (_ : Finite ι)
      (idx : ∀ (e₁ e₂ : ℕ), e₁ + e₂ = e → {a : Fin e₁ → Fin M // Function.Injective a} →
        {a' : Fin e₂ → Fin M' // Function.Injective a'} →
          (∀ i, Fin (deg i)) → (∀ i, Fin (deg' i)) → ι)
      (Dγ : ι → RelEffCartierDiv (baseChange R c A) e (𝟙 (Spec (CommRingCat.of A)))),
      (∀ (e₁ e₂ : ℕ) (he : e₁ + e₂ = e) (a : {a : Fin e₁ → Fin M // Function.Injective a})
        (a' : {a' : Fin e₂ → Fin M' // Function.Injective a'})
        (m : ∀ i, Fin (deg i))
        (m' : ∀ i, Fin (deg' i)),
        (Dγ (idx e₁ e₂ he a a' m m')).I =
          prodKerGraph (baseChange R c A)
            (fun j => (σ (a.val j) (m (a.val j))).val) (fun j => (σ (a.val j) (m
              (a.val j))).property) *
          prodKerGraph (baseChange R c A)
            (fun j => (σ' (a'.val j) (m' (a'.val j))).val) (fun j => (σ' (a'.val j) (m'
              (a'.val j))).property)) ∧
      (∀ i, (Dγ i).SupportedIn (pullback.fst c (specMap R A) ⁻¹ᵁ U)) := by
  classical
  have : IsSeparated (baseChange R c A) := inferInstance
  let V := pullback.fst c (specMap R A) ⁻¹ᵁ U
  have : SmoothOfRelativeDimension 1 (V.ι ≫ baseChange R c A) :=
    smoothOfRelativeDimension_one_preimage_ι_comp_snd c U (specMap R A)
  choose left injL facL using fun i =>
    exists_sections_injective_comp_fst_eq_comp_of_tensorProduct_algEquiv_pi
      R c A (B i) (deg i) (φ i) (z i) (hz i)
  choose right injR facR using fun i =>
    exists_sections_injective_comp_fst_eq_comp_of_tensorProduct_algEquiv_pi
      R c A (B' i) (deg' i) (φ' i) (z' i) (hz' i)
  let I := ChartIdx e M M' deg deg'
  let L (i : I) (j : Fin i.1.val.1) :=
    left (i.2.1.val j) (i.2.2.2.1 (i.2.1.val j))
  let H (i : I) (j : Fin i.1.val.2) :=
    right (i.2.2.1.val j) (i.2.2.2.2 (i.2.2.1.val j))
  have charts (i : I) := divisorOfLists V i.1.property (L i) (H i)
    (fun j => (facL (i.2.1.val j) (i.2.2.2.1 (i.2.1.val j))).elim fun y hy =>
      range_subset_preimage_of_comp_eq _ _ y _ hy U (hzU _))
    (fun j => (facR (i.2.2.1.val j) (i.2.2.2.2 (i.2.2.1.val j))).elim fun y hy =>
      range_subset_preimage_of_comp_eq _ _ y _ hy U (hz'U _))
  choose D supported ideal using charts
  refine ⟨left, right, injL, injR, facL, facR, ULift.{u} I, inferInstance,
    fun r s h a b m n => ⟨⟨(⟨r, by omega⟩, ⟨s, by omega⟩), h⟩, a, b, m, n⟩,
    fun i => D i.down, ?_, fun i => supported i.down⟩
  intro r s h a b m n
  exact ideal ⟨⟨(⟨r, by omega⟩, ⟨s, by omega⟩), h⟩, a, b, m, n⟩

end
end JacobianVarieties.Picard.Proofs.TwoSidedChartData
end ProofImplementation
