/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.Tactic.NormNum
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
public import Nyll.SchemeTheory.Modules.Tensor.PullbackMonoidal
public import Nyll.JacobianVarieties.Picard.Cohomology.FibreTwistIdealEulerCharacteristic
public import Nyll.AlgebraicCurves.Models.FinrankH1SectionsOfUnitEqZeroFinrankH0EqOne
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf

/-! Euler characteristic of the first line bundle on a component. -/

public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory NeronModelInfra
  AlgebraicCurve

namespace AlgebraicGeometry.RelPicard

theorem eulerChar_pullback_firstLine_sectionTwist_tensor_idealModule_eq
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    (U : C.Opens) [SmoothOfRelativeDimension 1 (U.ι ≫ c)]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (hεU : Set.range ε.val ⊆ (U : Set C))
    (e r : ℕ) (g : ℕ) (hr : g + e = r)
    (Dγ : RelEffCartierDiv c e (𝟙 (Spec (CommRingCat.of R)))) (hDγU : Dγ.SupportedIn U)
    (k : Type u) [Field k] [IsAlgClosed k] [DecidableEq (RatFunc k)]
    (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)) [IsReduced (pullback c s)]
    (M₁ M₂ : CurveModel k (RatFunc k)) (i₁ : M₁.C ⟶ pullback c s) (i₂ : M₂.C ⟶ pullback c s)
    [IsClosedImmersion i₁] [IsClosedImmersion i₂]
    (n : ℕ) (a b : Fin n → kˣ) (hi₁ : i₁ ≫ pullback.snd c s = M₁.toBase)
    (hcover : Set.range i₁.base ∪ Set.range i₂.base = Set.univ)
    (hinter : ∀ (p : M₁.C) (q : M₂.C), i₁.base p = i₂.base q →
          ∃ i, p = (M₁.placeEquiv.symm (RationalFunctionField.placeOfPoint k (a i : k))).val ∧
          q = (M₂.placeEquiv.symm (RationalFunctionField.placeOfPoint k (b i : k))).val)
    (hεinf : i₁.base (M₁.placeEquiv.symm (RationalFunctionField.placeInfty k)).val =
      ((sectionFibrePoint ε s).val).base (IsLocalRing.closedPoint k))
    (hcomp : Set.range i₁.base ∩ ((pullback.fst c s ⁻¹ᵁ U : (pullback c s).Opens) : Set ↥(pullback
      c s)) =
          connectedComponentIn ((pullback.fst c s ⁻¹ᵁ U : (pullback c s).Opens) : Set ↥(pullback c
            s)) (((sectionFibrePoint ε s).val).base (IsLocalRing.closedPoint k)))
    (hnodesU : ∀ i, i₁.base (M₁.placeEquiv.symm (RationalFunctionField.placeOfPoint k
      (a i : k))).val
      ∉
          (pullback.fst c s ⁻¹ᵁ U : (pullback c s).Opens))
    (hW₁ : ∃ W₁ : (pullback c s).Opens, (W₁ : Set ↥(pullback c s)) = (Set.range i₂.base)ᶜ ∧
          IsOpenImmersion ((i₁ ⁻¹ᵁ W₁).ι ≫ i₁))
    (hDγcomp : (pullback.fst c s).base ⁻¹' ((Dγ.I.subschemeι ≫ pullback.fst c (𝟙 _)).base ''
      Set.univ) ⊆
        connectedComponentIn ((pullback.fst c s ⁻¹ᵁ U : (pullback c s).Opens) : Set ↥(pullback c s))
          (((sectionFibrePoint ε s).val).base (IsLocalRing.closedPoint k))) :
    ∀ 𝒲' : M₁.C.TwoAffineOpenCover,
      (Module.finrank k ↥(𝒲'.sectionsOf M₁.toBase ((Scheme.Modules.pullback i₁).obj
          (sectionTwist c ε s r ⊗ (Dγ.pullbackAlong s (Category.comp_id s)).idealModule))).H0 : ℤ) -
        Module.finrank k (𝒲'.sectionsOf M₁.toBase ((Scheme.Modules.pullback i₁).obj
          (sectionTwist c ε s r ⊗ (Dγ.pullbackAlong s (Category.comp_id s)).idealModule))).H1 = g +
            1 := by
  intro V
  obtain ⟨W, complement, immersion⟩ := hW₁
  have covers : (W : Set ↥(Limits.pullback c s)) ⊆ Set.range i₁.base := by
    rw [complement]
    intro z hz
    exact (Set.eq_univ_iff_forall.mp hcover z).resolve_right hz
  have inside : Set.range i₁.base ∩ ((pullback.fst c s ⁻¹ᵁ U : (pullback c s).Opens) : Set _) ⊆
      (W : Set ↥(Limits.pullback c s)) := by
    rw [complement]
    rintro _ ⟨⟨p, rfl⟩, hu⟩ ⟨q, eq⟩
    obtain ⟨j, rfl, _⟩ := hinter p q eq.symm
    exact hnodesU j hu
  let B := Dγ.pullbackAlong s (Category.comp_id s)
  have bInside : (B.I.support : Set _) ⊆ (W : Set ↥(Limits.pullback c s)) := by
    rw [hcomp] at inside
    refine Set.Subset.trans ?_ (hDγcomp.trans inside)
    intro z hz
    let j := mapOnProdOver c s (Category.comp_id s)
    change z ∈ ((Dγ.I.comap j).support : Set _) at hz
    rw [Scheme.IdealSheafData.support_comap] at hz
    change j z ∈ (Dγ.I.support : Set _) at hz
    rw [← Scheme.IdealSheafData.range_subschemeι] at hz
    obtain ⟨x, hx⟩ := hz
    refine ⟨x, Set.mem_univ _, ?_⟩
    rw [Scheme.Hom.comp_apply, hx, ← Scheme.Hom.comp_apply]
    exact congrArg (fun f : pullback c s ⟶ C => f z) (mapOnProdOver_fst c s (Category.comp_id s))
  obtain ⟨P, eq, hp, graph⟩ := Component.marked U ε hεU s r
  have pInside : (P.I.support : Set _) ⊆ (W : Set ↥(Limits.pullback c s)) := by
    intro z hz
    refine inside ⟨?_, hp hz⟩
    obtain ⟨x, rfl⟩ := graph hz
    rw [Subsingleton.elim x (IsLocalRing.closedPoint k)]
    exact ⟨_, hεinf⟩
  have degree {d : ℕ} (D : RelEffCartierDiv c d s) (hd : D.SupportedIn U)
      (hw : (D.I.support : Set _) ⊆ (W : Set ↥(Limits.pullback c s))) :
      Scheme.IdealSheafData.HasEulerDegree i₁ M₁.toBase V D.I d := by
    have inv := D.isInvertible_I_of_supportedIn U hd
    have len := Component.lengthOnComponent i₁ W covers hi₁ hw (n := d)
      ⟨D.isFinite, D.finrank_eq⟩
    exact inv.hasEulerDegree i₁ M₁.toBase V (Component.line i₁ W inv hw) len.1 len.2
  have pos := degree P hp pInside
  rw [eq] at pos
  have neg := degree B (hDγU.pullbackAlong s (Category.comp_id s)) bInside
  have base : V.eulerNumber M₁.toBase (𝟙_ M₁.C.Modules) = 1 := by
    obtain ⟨h1, h0⟩ :=
      CurveModel.finrank_H1_sectionsOf_unit_eq_zero_and_finrank_H0_eq_one_of_ratFunc k M₁ V
    unfold Scheme.TwoAffineOpenCover.eulerNumber
    erw [h1, h0]
    omega
  let insertUnit := (λ_ (sectionTwist c ε s r ⊗ B.idealModule)).symm
  refine (V.eulerNumber_iso M₁.toBase ((Scheme.Modules.pullback i₁).mapIso insertUnit)).trans
    ((Component.twistedEuler i₁ M₁.toBase V pos neg (Scheme.Modules.IsInvertible.unit _)).trans ?_)
  erw [V.eulerNumber_iso M₁.toBase (Scheme.Modules.pullbackUnitIso i₁), base]
  omega

end AlgebraicGeometry.RelPicard
