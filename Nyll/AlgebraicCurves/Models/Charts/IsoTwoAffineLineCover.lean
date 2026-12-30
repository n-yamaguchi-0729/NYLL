/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Rational.CurveModelRatFunc
public import Nyll.AlgebraicCurves.Models.Construction.WithFieldIdentification
public import Nyll.SchemeTheory.ProjectiveSpace.ProjectiveLineRatFuncCoordinate
import Nyll.SchemeTheory.FunctionFields.ScalarFunctoriality
import Nyll.SchemeTheory.FunctionFields.PrimeDivisors.Infinity
import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineChartMorphisms
import StacksFrontier.AlgebraicGeometry.Scheme.Glueing.ProjectiveLineProper

/-! # Recognizing the projective line from two affine coordinates -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IntermediateField Polynomial

universe u

namespace AlgebraicCurve.CurveModel

theorem reciprocalCoordinate (k : Type u) [Field k] :
    ∃ σ : RatFunc k ≃ₐ[k] RatFunc k, σ RatFunc.X = RatFunc.X⁻¹ ∧ σ RatFunc.X⁻¹ = RatFunc.X := by
  let t := (RatFunc.X : RatFunc k)
  have tr : Transcendental k t := RatFunc.transcendental_X
  have tr' : Transcendental k t⁻¹ := fun h => tr (IsAlgebraic.inv_iff.mp h)
  have full : k⟮t⁻¹⟯ = ⊤ :=
    (FieldArithmetic.Chapter06.PrimeDivisorsAtInfinity.intermediateField_adjoin_inv_eq_adjoin
      tr).trans RatFunc.adjoin_X
  let σ := (RatFunc.algEquivOfTranscendental t⁻¹ tr').trans
    ((IntermediateField.equivOfEq full).trans IntermediateField.topEquiv)
  have h : σ t = t⁻¹ := RatFunc.algEquivOfTranscendental_X _ _
  exact ⟨σ, h, by change σ t⁻¹ = t; rw [map_inv₀, h, inv_inv]⟩

private theorem compareCoordinates (k : Type u) [Field k] {Z : Scheme.{u}}
    (a b : Spec (.of k[X]) ⟶ Z)
    (glue : Spec.map (CommRingCat.ofHom (algebraMap k[X] (Localization.Away (X : k[X])))) ≫ a =
      Spec.map (CommRingCat.ofHom (aeval (R := k)
        (IsLocalization.Away.invSelf (S := Localization.Away (X : k[X])) (X : k[X]))).toRingHom) ≫
        b) :
    projectiveLinePuncturedChart k ≫ a =
      Spec.map (CommRingCat.ofHom (projectiveLineOverlapInverseCoordinate k).toRingHom) ≫ b := by
  let B := Localization.Away (X : k[X])
  let x := projectiveLineOverlapCoordinate k
  let y := projectiveLineOverlapInverseCoordinate k
  have xy : x X * y X = 1 := by
    rw [projectiveLineOverlapCoordinate_apply]
    exact toLaurent_X_mul_overlapInverseCoordinate_X
  have unit := IsUnit.of_mul_eq_one _ xy
  let j : B →ₐ[k] LaurentPolynomial k :=
    IsLocalization.Away.liftAlgHom (f := x) (Polynomial.X : k[X]) unit
  have eval (p : k[X]) : j (algebraMap k[X] B p) = x p :=
    IsLocalization.Away.lift_eq (Polynomial.X : k[X]) (g := x.toRingHom) unit p
  have left : j.toRingHom.comp (algebraMap k[X] B) = Polynomial.toLaurent :=
    RingHom.ext fun p => (eval p).trans (projectiveLineOverlapCoordinate_apply k p)
  have right : j.comp (aeval (R := k) (IsLocalization.Away.invSelf (S := B) (X : k[X]))) = y := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, aeval_X]
    apply unit.mul_left_cancel
    rw [xy, ← eval, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  have eq := congrArg (Spec.map (CommRingCat.ofHom j.toRingHom) ≫ ·) glue
  rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, left,
    show j.toRingHom.comp (aeval (R := k)
      (IsLocalization.Away.invSelf (S := B) (X : k[X]))).toRingHom = y.toRingHom from
        congrArg AlgHom.toRingHom right] at eq
  exact eq

private theorem projectiveModel (k : Type u) [Field k] :
    ∃ (M : CurveModel k (RatFunc k)) (e : M.C ≅ projectiveLine k),
      e.hom ≫ (projectiveLineStructureMorphism k).val = M.toBase := by
  let c := (projectiveLineStructureMorphism k).val
  have : IsProper c := projectiveLine_isProper k
  have : SmoothOfRelativeDimension 1 c := by
    let : IsZariskiLocalAtSource (@SmoothOfRelativeDimension 1) :=
      HasRingHomProperty.instIsZariskiLocalAtSource
    apply IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension 1)
      (projectiveLineGluingData k).openCover
    intro i
    change SmoothOfRelativeDimension 1 ((projectiveLineGluingData k).ι i ≫ c)
    erw [projectiveLineChart_comp_structureMorphism_algebraMap k i]
    exact smoothOfRelativeDimension_one_Spec_polynomial k
  let j := projectiveLineXChart k
  let E := (j.functionFieldRingEquivOfIsOpenImmersion.trans
    (affineLineFunctionFieldEquiv k).toRingEquiv).symm
  have scalar (r : k) : E (algebraMap k (RatFunc k) r) = baseToFunctionField c r := by
    apply E.symm.injective
    rw [RingEquiv.symm_apply_apply]
    change _ = affineLineFunctionFieldEquiv k
      (j.denseFieldMap j.denseRange_of_isOpenImmersion (baseToFunctionField c r))
    erw [Scheme.Hom.functionFieldMap_baseToFunctionField,
      projectiveLineChart_comp_structureMorphism_algebraMap k (projectiveLineXIndex k),
      baseToFunctionField_specMap_algebraMap, AlgEquiv.commutes]
    exact IsScalarTower.algebraMap_apply k k[X] (RatFunc k) r
  exact ⟨withFieldIdentification c E scalar, Iso.refl _, Category.id_comp _⟩

theorem exists_iso_of_twoAffineLineCover
    (κ : Type u) [Field κ] [IsAlgClosed κ] {Z : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of κ))
    (i₀ i₁ : Spec (CommRingCat.of (Polynomial κ)) ⟶ Z) [IsOpenImmersion i₀] [IsOpenImmersion i₁]
    (hi₀ : i₀ ≫ z = Spec.map (CommRingCat.ofHom (algebraMap κ (Polynomial κ))))
    (hi₁ : i₁ ≫ z = Spec.map (CommRingCat.ofHom (algebraMap κ (Polynomial κ))))
    (hcov : Set.range i₀.base ∪ Set.range i₁.base = Set.univ)
    (hglue : Spec.map (CommRingCat.ofHom (algebraMap (Polynomial κ) (Localization.Away (X :
      Polynomial κ)))) ≫ i₀ =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval (R := κ)
        (IsLocalization.Away.invSelf (S := Localization.Away (X : Polynomial κ)) (X : Polynomial
          κ))).toRingHom) ≫ i₁)
    (hmeet : Set.range i₀.base ∩ Set.range i₁.base ⊆
      Set.range (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial κ) (Localization.Away (X :
        Polynomial κ)))) ≫ i₀).base) :
    ∃ (M : CurveModel κ (RatFunc κ)) (e : M.C ≅ Z), e.hom ≫ z = M.toBase := by
  let A := Spec (CommRingCat.of κ[X])
  let l := projectiveLinePuncturedChart κ
  let r := Spec.map (CommRingCat.ofHom (projectiveLineOverlapInverseCoordinate κ).toRingHom)
  let x := projectiveLineXChart κ
  let y := projectiveLineYChart κ
  have agree : l ≫ i₀ = r ≫ i₁ := compareCoordinates κ i₀ i₁ hglue
  have overlap : IsPullback r l i₁ i₀ := by
    apply IsOpenImmersion.isPullback _ _ _ _ agree
    apply TopologicalSpace.Opens.ext
    change i₀ ⁻¹' Set.range i₁ = Set.range l
    refine Set.Subset.antisymm ?_ ?_
    · intro a ha
      obtain ⟨w, hw⟩ := hmeet ⟨⟨a, rfl⟩, ha⟩
      apply (mem_range_projectiveLinePuncturedChart_iff κ a).mpr
      have eq := i₀.isOpenEmbedding.injective hw
      have mem : a ∈ Set.range (Spec.map (CommRingCat.ofHom
          (algebraMap κ[X] (Localization.Away (X : κ[X]))))).base := ⟨w, eq⟩
      change a ∈ Set.range (PrimeSpectrum.comap
        (algebraMap κ[X] (Localization.Away (X : κ[X])))) at mem
      rw [PrimeSpectrum.localization_away_comap_range _ (Polynomial.X : κ[X])] at mem
      exact mem
    · rintro _ ⟨w, rfl⟩
      exact ⟨r w, congrArg (fun f => f w) agree.symm⟩
  let a : Bool → (A ⟶ Z) := fun i => cond i i₁ i₀
  let b : Bool → (A ⟶ projectiveLine κ) := fun i => cond i y x
  let cover : Z.OpenCover := Scheme.Cover.mkOfCovers Bool (fun _ => A) a
    (fun w => by
      have hw : w ∈ Set.range i₀.base ∪ Set.range i₁.base := hcov.symm ▸ Set.mem_univ w
      rcases hw with ⟨s, hs⟩ | ⟨s, hs⟩
      · exact ⟨false, s, hs⟩
      · exact ⟨true, s, hs⟩)
    (by
      rintro (_ | _)
      · exact inferInstanceAs (IsOpenImmersion i₀)
      · exact inferInstanceAs (IsOpenImmersion i₁))
  have compat (i j : Bool) : pullback.fst (a i) (a j) ≫ b i =
      pullback.snd (a i) (a j) ≫ b j := by
    have sq := isPullback_projectiveLineCharts κ
    cases i <;> cases j
    · exact congrArg (· ≫ x) ((cancel_mono i₀).mp pullback.condition)
    · change pullback.fst i₀ i₁ ≫ x = pullback.snd i₀ i₁ ≫ y
      rw [← overlap.flip.isoPullback_inv_fst, ← overlap.flip.isoPullback_inv_snd,
        Category.assoc, Category.assoc, sq.w]
    · change pullback.fst i₁ i₀ ≫ y = pullback.snd i₁ i₀ ≫ x
      rw [← overlap.isoPullback_inv_fst, ← overlap.isoPullback_inv_snd,
        Category.assoc, Category.assoc, sq.flip.w]
    · exact congrArg (· ≫ y) ((cancel_mono i₁).mp pullback.condition)
  let g := cover.glueMorphisms b compat
  have gx : i₀ ≫ g = x := cover.ι_glueMorphisms b compat false
  have gy : i₁ ≫ g = y := cover.ι_glueMorphisms b compat true
  let f := projectiveLineDesc i₀ i₁ agree
  have fx : x ≫ f = i₀ := projectiveLineXChart_comp_desc _ _ _
  have fy : y ≫ f = i₁ := projectiveLineYChart_comp_desc _ _ _
  have fg : f ≫ g = 𝟙 _ := by
    apply projectiveLine_hom_ext
    · rw [← Category.assoc, fx, gx, Category.comp_id]
    · rw [← Category.assoc, fy, gy, Category.comp_id]
  have gf : g ≫ f = 𝟙 _ := by
    apply cover.hom_ext
    rintro (_ | _)
    · change i₀ ≫ g ≫ f = i₀ ≫ 𝟙 _
      rw [← Category.assoc, gx, fx, Category.comp_id]
    · change i₁ ≫ g ≫ f = i₁ ≫ 𝟙 _
      rw [← Category.assoc, gy, fy, Category.comp_id]
  have base : f ≫ z = (projectiveLineStructureMorphism κ).val := by
    apply projectiveLine_hom_ext
    · rw [← Category.assoc, fx, hi₀]
      exact (projectiveLineXChart_comp_structureMorphism κ).symm
    · rw [← Category.assoc, fy, hi₁]
      exact (projectiveLineYChart_comp_structureMorphism κ).symm
  obtain ⟨M, e, he⟩ := projectiveModel κ
  let iso : projectiveLine κ ≅ Z := ⟨f, g, fg, gf⟩
  refine ⟨M, e ≪≫ iso, ?_⟩
  change (e.hom ≫ f) ≫ z = _
  rw [Category.assoc, base, he]

end AlgebraicCurve.CurveModel

end
