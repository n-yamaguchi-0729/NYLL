/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.AdjunctionGroupPoints
public import Nyll.JacobianVarieties.Generalized.ModulusDivisorScalarPoints
public import Nyll.JacobianVarieties.Albanese.CorrectedDivisorSums
public import Nyll.JacobianVarieties.Albanese.OpenCurveSumChoice
public import Nyll.JacobianVarieties.Generalized.PicardZeroLocalSums
public import Nyll.JacobianVarieties.Generalized.ModulusMapScalarExtension
public import Nyll.JacobianVarieties.Generalized.DivisorScalarExtensionClasses
public import Nyll.JacobianVarieties.Albanese.DivisorSumEvaluation
public import Nyll.JacobianVarieties.Albanese.FiniteSums
public import Nyll.AlgebraicCurves.RelativeDivisors.BaseChange.ChangeBasePointSums
public import Nyll.AlgebraicCurves.RelativeDivisors.Support.SupportedDivisorGeometricTuples
public import Nyll.AlgebraicCurves.Geometry.Picard.GroupLaw.CommGroupRelativeLaw
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-! # Geometric values of corrected divisor sums under scalar extension

An actual supported divisor over an algebraically closed extension is
decomposed into points, retaining every multiplicity. Its projected tuple
represents the original family. The two constructed regular sums therefore
agree under the native group-point adjunction, including the degree correction.
No modulus condition on the target map is needed for this comparison.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry.SmoothProperCurve
open NeronModelInfra GoodReductionJacobian JacobianVarieties.Albanese
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace AlgebraicGeometry.GeneralizedJacobian

variable {K : Type u} [Field K] {C : Scheme.{u}}
  (c : C ⟶ Spec (CommRingCat.of K))
  [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
  {d : ℕ} (D : RelEffCartierDiv c d (𝟙 (Spec (CommRingCat.of K))))
  (ε : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
    Over.mk ((modulusComplement (modulusCurveMap D)).ι ≫ c))
  (G : CommGrp (Over (Spec (CommRingCat.of K)))) [IsSeparated G.X.hom]
  (q : Over.mk ((modulusComplement (modulusCurveMap D)).ι ≫ c) ⟶ G.X)

/-- Evaluate a corrected family on any tuple presenting its open divisor. -/
private theorem value_modulusFamilySum_tuple
    (e : SchemeHomOver (𝟙 (Spec (CommRingCat.of K)))
      ((modulusComplement (modulusCurveMap D)).ι ≫ c))
    {B : Scheme.{u}} {b : B ⟶ Spec (CommRingCat.of K)} [IsSeparated b]
    (H : RelativeGroupLaw K b) (hc : H.IsCommutative)
    (f : SchemeHomOver ((modulusComplement (modulusCurveMap D)).ι ≫ c) b)
    {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)} {n : ℕ}
    (E : RelEffCartierDiv c n t) (hE : E.SupportedIn (modulusComplement (modulusCurveMap D)))
    (xs : Fin n → SchemeHomOver t ((modulusComplement (modulusCurveMap D)).ι ≫ c))
    (hxs : (E.restrictToOpen c (modulusComplement (modulusCurveMap D)) hE).I =
      prodKerGraph ((modulusComplement (modulusCurveMap D)).ι ≫ c)
        (fun i => (xs i).val) (fun i => (xs i).property))
    {A : Type*} [AddCommGroup A] (v : SchemeHomOver t b → A)
    (hv : v (H.one t) = 0) (hm : ∀ x y, v (H.mul t x y) = v x + v y) :
    v (modulusFamilySum c D e H hc f E hE) =
      (List.ofFn (fun i => v (NeronModelInfra.schemeHomOverComp (xs i) f))).sum -
        n • v (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t)
          (GoodReductionJacobian.schemeHomOverComp e.val e.property f)) := by
  let U := modulusComplement (modulusCurveMap D)
  let S := chooseOpenCurveSum c U H f n hc e
  refine (value_correctedSupportedDivisorSum c U S.universal H S.sum
    (GoodReductionJacobian.schemeHomOverComp e.val e.property f) E hE v hv hm).trans ?_
  rw [supportedDivisorSum_evaluate_tuple c U S.universal S.tupleMap S.tupleMap_toBase
    S.tuple_ideal H f S.sum S.tuple_sum t xs E hE hxs, H.value_sumList t v hv hm]
  exact congrArg (fun ys : List A => ys.sum - n • v (GoodReductionJacobian.schemeHomOverComp
    t (Category.comp_id t) (GoodReductionJacobian.schemeHomOverComp e.val e.property f)))
    List.map_ofFn

private theorem commGroupPointValue_base {F : Type u} [Field F]
    (B : CommGrp (Over (Spec (CommRingCat.of F)))) {T X : Scheme.{u}}
    (t : T ⟶ Spec (CommRingCat.of F)) {f : X ⟶ Spec (CommRingCat.of F)}
    (b : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ Over.mk f)
    (p : Over.mk f ⟶ B.X) :
    commGroupPointValue B t (GoodReductionJacobian.schemeHomOverComp t (Category.comp_id t)
      (GoodReductionJacobian.schemeHomOverComp b.left (Over.w b) ⟨p.left, Over.w p⟩)) =
        Additive.ofMul ((Over.homMk t (Category.comp_id _) :
          Over.mk t ⟶ Over.mk (𝟙 (Spec (CommRingCat.of F)))) ≫ b ≫ p) := rfl

private theorem prodKerGraph_congr_points {S X T : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S}
    {n : ℕ} {a b : Fin n → (T ⟶ X)} {ha : ∀ i, a i ≫ f = g} {hb : ∀ i, b i ≫ f = g}
    (h : ∀ i, a i = b i) : prodKerGraph f a ha = prodKerGraph f b hb := by
  obtain rfl := funext h
  rfl

/-- The actual corrected sum of a geometric divisor commutes with the
full-divisor scalar extension and the native target-group pullback. -/
theorem modulusFamilySum_scalarExtension_geometric
    (L : Type u) [Field L] [Algebra K L] [IsAlgClosed L]
    {n : ℕ}
    (E : RelEffCartierDiv c n (𝟙 (Spec (CommRingCat.of L)) ≫ specMap K L))
    (hE : E.SupportedIn (modulusComplement (modulusCurveMap D))) :
    let cL := baseChange K c L
    let DL := D.changeBaseOfIdentity (specMap K L)
    let εL := modulusBasepointScalarExtension c D L ε
    let extendedGroup := (GroupSchemes.baseChange (specMap K L)).obj G
    let _ : IsSeparated extendedGroup.X.hom := by
      change IsSeparated (pullback.snd G.X.hom (specMap K L))
      infer_instance
    let qL := modulusGroupMapScalarExtension c D L G q
    let EL := (RelEffCartierDiv.changeBaseEquiv c (specMap K L) (𝟙 _) n).symm E
    let hEL := divisorScalarExtensionSupported c D L (𝟙 _) E hE
    (Over.mapPullbackAdj (specMap K L)).homEquiv
        (Over.mk (𝟙 (Spec (CommRingCat.of L)))) G.X
        (commGroupPointEquiv G (𝟙 (Spec (CommRingCat.of L)) ≫ specMap K L)
          (modulusFamilySum c D ⟨ε.left, Over.w ε⟩ (commGroupRelativeLaw G)
            (commGroupRelativeLaw_isCommutative G) ⟨q.left, Over.w q⟩ E hE)) =
      commGroupPointEquiv extendedGroup (𝟙 (Spec (CommRingCat.of L)))
        (modulusFamilySum cL DL ⟨εL.left, Over.w εL⟩ (commGroupRelativeLaw extendedGroup)
          (commGroupRelativeLaw_isCommutative extendedGroup) ⟨qL.left, Over.w qL⟩ EL hEL) := by
  intro cL DL εL extendedGroup separatedGL qL EL hEL
  let T := Over.mk (𝟙 (Spec (CommRingCat.of L)))
  let U := modulusComplement (modulusCurveMap D)
  let UL := modulusComplement (modulusCurveMap DL)
  let adj := Over.mapPullbackAdj (specMap K L)
  let φ : Additive ((Over.map (specMap K L)).obj T ⟶ G.X) ≃+
      Additive (T ⟶ extendedGroup.X) := (adj.homMulEquiv G.X T).toAdditive
  let vK : SchemeHomOver (T.hom ≫ specMap K L) G.X.hom →
      Additive (T ⟶ extendedGroup.X) := fun x =>
    φ (commGroupPointValue G (T.hom ≫ specMap K L) x)
  let vL : SchemeHomOver T.hom extendedGroup.X.hom →
      Additive (T ⟶ extendedGroup.X) := commGroupPointValue extendedGroup T.hom
  have hvK₁ : vK ((commGroupRelativeLaw G).one (T.hom ≫ specMap K L)) = 0 := by
    change φ (commGroupPointValue G _ ((commGroupRelativeLaw G).one _)) = 0
    rw [commGroupPointValue_one, map_zero]
  have hvK₂ (x y : SchemeHomOver (T.hom ≫ specMap K L) G.X.hom) :
      vK ((commGroupRelativeLaw G).mul (T.hom ≫ specMap K L) x y) = vK x + vK y := by
    change φ (commGroupPointValue G (T.hom ≫ specMap K L)
      ((commGroupRelativeLaw G).mul (T.hom ≫ specMap K L) x y)) =
      φ (commGroupPointValue G (T.hom ≫ specMap K L) x) +
        φ (commGroupPointValue G (T.hom ≫ specMap K L) y)
    rw [commGroupPointValue_mul]
    exact φ.map_add _ _
  let qK : SchemeHomOver (U.ι ≫ c) G.X.hom := ⟨q.left, Over.w q⟩
  let qL' : SchemeHomOver (UL.ι ≫ cL) extendedGroup.X.hom := ⟨qL.left, Over.w qL⟩
  obtain ⟨xsL, hfullL, hopenL⟩ :=
    RelEffCartierDiv.exists_supported_geometric_tuple cL UL EL hEL
  let extendedPoints : Fin n → (T ⟶ Over.mk (UL.ι ≫ cL)) := fun i =>
    Over.homMk (xsL i).val (xsL i).property
  let xs : Fin n → SchemeHomOver (T.hom ≫ specMap K L) (U.ι ≫ c) := fun i =>
    ⟨(divisorScalarExtensionPoint c D L (extendedPoints i)).left,
      Over.w (divisorScalarExtensionPoint c D L (extendedPoints i))⟩
  have hfull : E.I = prodKerGraph c (fun i => (xs i).val ≫ U.ι)
      (fun i => (Category.assoc _ _ _).trans (xs i).property) := by
    let ps : Fin n → SchemeHomOver T.hom cL := fun i =>
      ⟨(xsL i).val ≫ UL.ι, (Category.assoc _ _ _).trans (xsL i).property⟩
    have hproj := RelEffCartierDiv.changeBaseEquiv_I_eq_prodKerGraph c
      (specMap K L) T.hom EL ps hfullL
    simp only [EL, T, Over.mk_hom, Equiv.apply_symm_apply] at hproj
    exact hproj.trans (prodKerGraph_congr_points fun i =>
      (divisorScalarExtensionPoint_inclusion c D L (extendedPoints i)).symm)
  have hopen : (E.restrictToOpen c U hE).I =
      prodKerGraph (U.ι ≫ c) (fun i => (xs i).val) (fun i => (xs i).property) := by
    rw [RelEffCartierDiv.restrictToOpen_I, hfull]
    exact RelEffCartierDiv.prodKerGraph_comap_openProdMap c U xs
  have hvalues (i : Fin n) :
      vK (NeronModelInfra.schemeHomOverComp (xs i) qK) =
        vL (NeronModelInfra.schemeHomOverComp (xsL i) qL') := by
    change Additive.ofMul
      (adj.homEquiv T G.X
        (divisorScalarExtensionPoint c D L (extendedPoints i) ≫ q)) =
      Additive.ofMul (extendedPoints i ≫ qL)
    exact congrArg Additive.ofMul
      (modulusGroupMapScalarExtension_point c D L G q (extendedPoints i)).symm
  have hbase :
      vK (GoodReductionJacobian.schemeHomOverComp (T.hom ≫ specMap K L)
        (Category.comp_id _) (GoodReductionJacobian.schemeHomOverComp
          ε.left (Over.w ε) qK)) =
      vL (GoodReductionJacobian.schemeHomOverComp T.hom (Category.comp_id _)
        (GoodReductionJacobian.schemeHomOverComp εL.left (Over.w εL) qL')) := by
    let a : T ⟶ T := Over.homMk T.hom (Category.comp_id _)
    have hp := modulusGroupMapScalarExtension_point c D L G q (a ≫ εL)
    have he : divisorScalarExtensionPoint c D L (a ≫ εL) =
        (Over.homMk (T.hom ≫ specMap K L) (Category.comp_id _) :
          (Over.map (specMap K L)).obj T ⟶
            Over.mk (𝟙 (Spec (CommRingCat.of K)))) ≫ ε :=
      modulusBasepointScalarExtension_project c D L ε T
    rw [he, Category.assoc, Category.assoc] at hp
    refine (congrArg φ (commGroupPointValue_base G (T.hom ≫ specMap K L) ε q)).trans ?_
    refine Eq.trans ?_ (commGroupPointValue_base extendedGroup T.hom εL qL).symm
    exact congrArg Additive.ofMul hp.symm
  apply (Additive.ofMul : (T ⟶ extendedGroup.X) ≃ Additive (T ⟶ extendedGroup.X)).injective
  refine (value_modulusFamilySum_tuple c D ⟨ε.left, Over.w ε⟩ (commGroupRelativeLaw G)
    (commGroupRelativeLaw_isCommutative G) qK E hE xs hopen vK hvK₁ hvK₂).trans ?_
  refine Eq.trans ?_ (value_modulusFamilySum_tuple cL DL ⟨εL.left, Over.w εL⟩
    (commGroupRelativeLaw extendedGroup) (commGroupRelativeLaw_isCommutative extendedGroup)
    qL' EL hEL xsL hopenL vL (commGroupPointValue_one extendedGroup T.hom)
    (commGroupPointValue_mul extendedGroup T.hom)).symm
  exact congrArg₂ (· - ·)
    (congrArg (fun f : Fin n → Additive (T ⟶ extendedGroup.X) => (List.ofFn f).sum)
      (funext hvalues))
    (congrArg (n • ·) hbase)

end AlgebraicGeometry.GeneralizedJacobian
