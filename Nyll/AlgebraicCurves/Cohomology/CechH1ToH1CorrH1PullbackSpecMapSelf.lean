/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineOpenCoverH1BaseChange
public import Nyll.AlgebraicCurves.Models.Points.Places
public import Mathlib.Topology.Inseparable
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.AlgebraicCurves.Cohomology.Cech.Maps
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Places.Restriction.RestrictionComposition
public import Nyll.AlgebraicCurves.Places.Restriction.PlacesOfPreimageEqPreimageRestrictAlongPlacesOf
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.LocalSections.GermToFunctionFieldInfMemLSpaceOnInterPlacesOf
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.LocalSections.GermToFunctionFieldMemLSpaceOnPlacesOf
public import Nyll.AlgebraicCurves.Cohomology.CechH1ToH1MkEqCechH1ToH1PullbackMkEq
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.SchemeTheory.FunctionFields.StructureMorphism

import Nyll.SchemeTheory.FunctionFields.OpenImmersion
import Nyll.SchemeTheory.FunctionFields.ScalarFunctoriality
import Nyll.SchemeTheory.FunctionFields.GenericFieldSourceNaturality
import Nyll.SchemeTheory.FunctionFields.StalkFunctoriality

/-! # Descent of a correspondence along a trivial base change

The inverse isomorphism of schemes gives the inverse on the two-chart
cohomology and an inverse on the actual overlap sections. Descend the
output representative itself. At the level of places the change of
coordinates acts by restriction along the generic field equivalence.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.TwoAffineOpenCover

universe u

namespace AlgebraicCurve
namespace CorrespondenceDescent

section Fields

variable {K E F L : Type*} [Field K] [Field E] [Field F] [Field L]
  [Algebra K E] [Algebra K F] [Algebra K L]

private theorem compareClass {S T S' T' : Set (Place K E)}
    {c : S ∪ T = Set.univ} {d : S' ∪ T' = Set.univ}
    {x : lSpaceOn (S ∩ T) (0 : Divisor K E)} {y : lSpaceOn (S' ∩ T') (0 : Divisor K E)}
    (left : S = S') (right : T = T') (eq : x.val = y.val) :
    cechH1ToH1 c 0 (Submodule.Quotient.mk x) = cechH1ToH1 d 0 (Submodule.Quotient.mk y) := by
  cases left
  cases right
  exact congrArg (fun a => cechH1ToH1 c 0 (Submodule.Quotient.mk a)) (Subtype.ext eq)

variable (e : E ≃ₐ[K] F) (he : e.toAlgHom.toRingHom.IsIntegral)
    (φ : E →ₐ[K] L) (hφ : φ.toRingHom.IsIntegral)

include hφ in
private theorem integral : (φ.comp e.symm.toAlgHom).toRingHom.IsIntegral :=
  RingHom.IsIntegral.trans _ _ (RingHom.isIntegral_of_surjective _ e.symm.surjective) hφ

private theorem changeTrace (z : L) :
    traceFunAlong (φ.comp e.symm.toAlgHom) z = e (traceFunAlong φ z) := by
  let : Algebra F L := algebraAlong (φ.comp e.symm.toAlgHom)
  let : Algebra E L := algebraAlong φ
  exact Algebra.trace_eq_of_equiv_equiv (A₁ := F) (B₁ := L) (A₂ := E) (B₂ := L)
    e.symm.toRingEquiv (RingEquiv.refl L) (RingHom.ext fun _ => rfl) z

private theorem transport (ht : TraceIntegralAlong φ hφ) :
    TraceIntegralAlong (φ.comp e.symm.toAlgHom) (integral e φ hφ) := by
  intro v z h
  rw [changeTrace]
  have finite : e.toAlgHom.toRingHom.IsIntegral := RingHom.isIntegral_of_surjective _ e.surjective
  refine ht (v.restrictAlong e.toAlgHom finite) z fun w eq => h w ?_
  apply Place.ext
  apply ValuationSubring.ext
  intro b
  change e.symm b ∈ (w.restrictAlong φ hφ).toValuationSubring ↔ b ∈ v.toValuationSubring
  rw [eq]
  change e (e.symm b) ∈ v.toValuationSubring ↔ _
  rw [e.apply_symm_apply]

private theorem reindex {A : Set (Place K E)} {B : Set (Place K F)}
    (eq : B = Place.restrictAlong e.toAlgHom he ⁻¹' A) :
    Place.restrictAlong (φ.comp e.symm.toAlgHom) (integral e φ hφ) ⁻¹' B =
      Place.restrictAlong φ hφ ⁻¹' A := by
  rw [eq]
  change (Place.restrictAlong e.toAlgHom he ∘
    Place.restrictAlong (φ.comp e.symm.toAlgHom) (integral e φ hφ)) ⁻¹' A = _
  refine congrArg (fun r => r ⁻¹' A) (funext fun w => ?_)
  apply Place.ext
  apply ValuationSubring.ext
  intro a
  change φ (e.symm (e a)) ∈ w.toValuationSubring ↔ φ a ∈ w.toValuationSubring
  rw [e.symm_apply_apply]

end Fields

variable {K : Type u} [Field K] {X Y Z : Scheme.{u}}

/-- The section and cohomology class can be descended together. -/
private theorem descend (c : X ⟶ Spec (.of K)) (W : X.TwoAffineOpenCover)
    [IsIso (pullback.fst c (specMap K K))]
    (hp : pullback.fst c (specMap K K) ≫ c = pullback.snd c (specMap K K))
    (z : (W.structureSheafSections c).H1)
    (b : ((W.pullback c K).cover (pullback.snd c (specMap K K))).A01)
    (hb : H1baseChangeMap W c K z = Submodule.Quotient.mk b) :
    ∃ a : (W.cover c).A01,
      z = Submodule.Quotient.mk a ∧ (HomOver.baseChange W c K).map01 a = b := by
  let p := pullback.fst c (specMap K K)
  let V := W.pullback c K
  let q : HomOver (RingHom.id K) V (pullback.snd c (specMap K K)) W c :=
    ⟨inv p, by rw [← hp, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
               exact IsIso.inv_hom_id_assoc p c,
      by change W.U0 ≤ (inv p ≫ p) ⁻¹ᵁ W.U0
         rw [IsIso.inv_hom_id]
         exact le_rfl,
      by change W.U1 ≤ (inv p ≫ p) ⁻¹ᵁ W.U1
         rw [IsIso.inv_hom_id]
         exact le_rfl⟩
  let j := HomOver.baseChange W c K
  refine ⟨q.map01 b, ?_, ?_⟩
  · have id := HomOver.H1map_congr (f := q.comp j) (g := HomOver.id W c)
      (IsIso.inv_hom_id p) z
    rw [HomOver.comp_H1map, HomOver.id_H1map] at id
    exact id.symm.trans (congrArg q.H1map hb)
  · have id : q.hom.appLE _ _ q.inf_le ≫ j.hom.appLE _ _ j.inf_le = 𝟙 _ := by
      refine (j.hom.appLE_comp_appLE q.hom _ _ _ q.inf_le j.inf_le).trans ?_
      exact (HomOver.same_app (IsIso.hom_inv_id p) _ le_rfl).trans (HomOver.identity_restriction _)
    exact congrArg (fun m : Γ(Limits.pullback c (specMap K K), V.U0 ⊓ V.U1) ⟶
      Γ(Limits.pullback c (specMap K K), V.U0 ⊓ V.U1) => m.hom b) id

variable [IsIntegral X] [IsIntegral Y] [IsIntegral Z]

private theorem coordinates (c : X ⟶ Spec (.of K)) (d : Y ⟶ Spec (.of K))
    (p : Y ⟶ X) [IsIso p] (hp : p ≫ c = d) :
    let := (baseToFunctionField c).toAlgebra
    let := (baseToFunctionField d).toAlgebra
    ∃ (e : X.functionField ≃ₐ[K] Y.functionField) (he : e.toAlgHom.toRingHom.IsIntegral),
      e.toAlgHom.toRingHom = p.denseFieldMap p.denseRange_of_isOpenImmersion ∧
      ∀ U : X.Opens, placesOf d (p ⁻¹ᵁ U) = Place.restrictAlong e.toAlgHom he ⁻¹' placesOf c U := by
  subst d
  let := (baseToFunctionField c).toAlgebra
  let := (baseToFunctionField (p ≫ c)).toAlgebra
  let D := p.denseRange_of_isOpenImmersion
  let e := AlgEquiv.ofBijective (Scheme.Hom.functionFieldAlgHomOver c p D)
    p.functionFieldMap_bijective_of_isOpenImmersion
  have he : e.toAlgHom.toRingHom.IsIntegral := RingHom.isIntegral_of_surjective _ e.surjective
  refine ⟨e, he, rfl, fun U => ?_⟩
  ext v
  have point (y : Y) :
      (algebraMap (Y.presheaf.stalk y) Y.functionField).range = v.toValuationSubring.toSubring ↔
      (algebraMap (X.presheaf.stalk (p y)) X.functionField).range =
        (v.restrictAlong e.toAlgHom he).toValuationSubring.toSubring := by
    rw [SetLike.ext_iff, SetLike.ext_iff, e.surjective.forall]
    exact forall_congr' fun a => iff_congr
      (p.functionFieldMap_mem_stalk_range_iff_of_isOpenImmersion D y a) Iff.rfl
  rw [Set.mem_preimage, mem_placesOf_iff, mem_placesOf_iff, p.homeomorph.surjective.exists]
  apply exists_congr
  intro y
  have closed : IsClosed ({p y} : Set X) ↔ IsClosed ({y} : Set Y) := by
    change IsClosed ({p.homeomorph y} : Set X) ↔ _
    rw [← Set.image_singleton, p.homeomorph.isClosed_image]
  exact and_congr Iff.rfl (and_congr closed.symm (point y))

private theorem factor (p : Y ⟶ X) [IsIso p] (a : Z ⟶ Y)
    [Algebra K X.functionField] [Algebra K Y.functionField] [Algebra K Z.functionField]
    (e : X.functionField ≃ₐ[K] Y.functionField)
    (he : e.toAlgHom.toRingHom = p.denseFieldMap p.denseRange_of_isOpenImmersion)
    (φ : X.functionField →ₐ[K] Z.functionField)
    (hφ : Z.fromSpecStalk (genericPoint Z) ≫ a ≫ p =
      Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ X.fromSpecStalk (genericPoint X)) :
    Z.fromSpecStalk (genericPoint Z) ≫ a =
      Spec.map (CommRingCat.ofHom (φ.comp e.symm.toAlgHom).toRingHom) ≫
        Y.fromSpecStalk (genericPoint Y) := by
  have h := EtaleFundamentalGroups.Spec_functionFieldMap_fromSpecStalk p
    p.denseRange_of_isOpenImmersion
  rw [← he] at h
  apply (cancel_mono p).mp
  rw [Category.assoc, hφ, Category.assoc, ← h, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  have comp : (φ.comp e.symm.toAlgHom).toRingHom.comp e.toAlgHom.toRingHom = φ.toRingHom :=
    RingHom.ext fun x => congrArg φ (e.symm_apply_apply x)
  rw [comp]

end CorrespondenceDescent

open CorrespondenceDescent

theorem cechH1ToH1_corrH1_of_pullback_specMap_self
    (K : Type u) [Field K] {X : Scheme.{u}} (cX : X ⟶ Spec (.of K))
    [IsIntegral X] [IsSeparated cX] [SmoothOfRelativeDimension 1 cX]
    [IsIntegral (Limits.pullback cX (specMap K K))]
    [IsSeparated (pullback.snd cX (specMap K K))]
    [SmoothOfRelativeDimension 1 (pullback.snd cX (specMap K K))]
    (W : X.TwoAffineOpenCover)
    {Y : Scheme.{u}} (y : Y ⟶ Spec (.of K)) [IsIntegral Y] [IsProper y] [SmoothOfRelativeDimension
      1 y]
    (πα πβ : Y ⟶ X) (_Hα : πα ≫ cX = y) (_Hβ : πβ ≫ cX = y)
    (πα₁ πβ₁ : Y ⟶ Limits.pullback cX (specMap K K))
    (hα₁ : πα₁ ≫ pullback.fst cX (specMap K K) = πα) (hβ₁ : πβ₁ ≫ pullback.fst cX (specMap K K) =
      πβ)
    (s : (W.cover cX).A01) (z : (W.structureSheafSections cX).H1)
    (hcore : letI X₁ := Limits.pullback cX (specMap K K)
      letI c₁ : X₁ ⟶ Spec (.of K) := pullback.snd cX (specMap K K)
      letI := (AlgebraicCurve.baseToFunctionField c₁).toAlgebra
      letI := (AlgebraicCurve.baseToFunctionField y).toAlgebra
      letI W₁ := W.pullback cX K
      ∀ [Nonempty (W₁.U0 ⊓ W₁.U1 : X₁.Opens)]
        (ψα ψβ : X₁.functionField →ₐ[K] Y.functionField)
        (_hψπα : Y.fromSpecStalk (genericPoint Y) ≫ πα₁ =
          Spec.map (CommRingCat.ofHom ψα.toRingHom) ≫ X₁.fromSpecStalk (genericPoint X₁))
        (_hψπβ : Y.fromSpecStalk (genericPoint Y) ≫ πβ₁ =
          Spec.map (CommRingCat.ofHom ψβ.toRingHom) ≫ X₁.fromSpecStalk (genericPoint X₁))
        (hψα : ψα.toRingHom.IsIntegral) (hψβ : ψβ.toRingHom.IsIntegral) (htrψα : TraceIntegralAlong
          ψα hψα)
        (hW₁ : AlgebraicCurve.placesOf c₁ W₁.U0 ∪ AlgebraicCurve.placesOf c₁ W₁.U1 = Set.univ)
        (hs₁ : (X₁.germToFunctionField (W₁.U0 ⊓ W₁.U1)).hom ((HomOver.baseChange W cX K).map01 s) ∈
          AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf c₁ W₁.U0 ∩ AlgebraicCurve.placesOf c₁
            W₁.U1)
            (0 : AlgebraicCurve.Divisor K X₁.functionField)),
        ∃ (sr₁ : (W₁.cover c₁).A01)
          (hsrr₁ : (X₁.germToFunctionField (W₁.U0 ⊓ W₁.U1)).hom sr₁ ∈
            AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf c₁ W₁.U0 ∩ AlgebraicCurve.placesOf c₁
              W₁.U1)
              (0 : AlgebraicCurve.Divisor K X₁.functionField))
          (x₁' : AlgebraicCurve.cechH1 ((AlgebraicCurve.Place.restrictAlong ψα hψα) ⁻¹'
            AlgebraicCurve.placesOf c₁ W₁.U0)
            ((AlgebraicCurve.Place.restrictAlong ψα hψα) ⁻¹' AlgebraicCurve.placesOf c₁ W₁.U1)
            (0 : AlgebraicCurve.Divisor K Y.functionField)),
          Scheme.TwoAffineOpenCover.H1baseChangeMap W cX K z = Submodule.Quotient.mk sr₁ ∧
          AlgebraicCurve.cechH1ToH1 (AlgebraicCurve.preimage_restrictAlong_union_eq_univ ψα hψα
            hW₁) 0 x₁' =
            AlgebraicCurve.cechH1ToH1 (AlgebraicCurve.preimage_restrictAlong_union_eq_univ ψβ hψβ
              hW₁) 0
              (AlgebraicCurve.cechH1.pullbackAlong ψβ hψβ _ _
                (Submodule.Quotient.mk ⟨(X₁.germToFunctionField (W₁.U0 ⊓ W₁.U1)).hom
                  ((HomOver.baseChange W cX K).map01 s), hs₁⟩)) ∧
          AlgebraicCurve.cechH1ToH1 hW₁ 0
              (Submodule.Quotient.mk ⟨(X₁.germToFunctionField (W₁.U0 ⊓ W₁.U1)).hom sr₁, hsrr₁⟩) =
            AlgebraicCurve.cechH1ToH1 hW₁ 0 (AlgebraicCurve.cechH1.traceAlong ψα hψα htrψα _ _
              x₁')) :
    letI := (AlgebraicCurve.baseToFunctionField cX).toAlgebra
    letI := (AlgebraicCurve.baseToFunctionField y).toAlgebra
    ∀ [Nonempty (W.U0 ⊓ W.U1 : X.Opens)]
      (φα φβ : X.functionField →ₐ[K] Y.functionField)
      (_hφπα : Y.fromSpecStalk (genericPoint Y) ≫ πα =
        Spec.map (CommRingCat.ofHom φα.toRingHom) ≫ X.fromSpecStalk (genericPoint X))
      (_hφπβ : Y.fromSpecStalk (genericPoint Y) ≫ πβ =
        Spec.map (CommRingCat.ofHom φβ.toRingHom) ≫ X.fromSpecStalk (genericPoint X))
      (hφα : φα.toRingHom.IsIntegral) (hφβ : φβ.toRingHom.IsIntegral) (htrα : TraceIntegralAlong φα
        hφα)
      (hW : AlgebraicCurve.placesOf cX W.U0 ∪ AlgebraicCurve.placesOf cX W.U1 = Set.univ)
      (hsr : (X.germToFunctionField (W.U0 ⊓ W.U1)).hom s ∈
        AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf cX W.U0 ∩ AlgebraicCurve.placesOf cX W.U1)
          (0 : AlgebraicCurve.Divisor K X.functionField)),
      ∃ (sr : (W.cover cX).A01)
        (hsrr : (X.germToFunctionField (W.U0 ⊓ W.U1)).hom sr ∈
          AlgebraicCurve.lSpaceOn (AlgebraicCurve.placesOf cX W.U0 ∩ AlgebraicCurve.placesOf cX
            W.U1)
            (0 : AlgebraicCurve.Divisor K X.functionField))
        (x' : AlgebraicCurve.cechH1 ((AlgebraicCurve.Place.restrictAlong φα hφα) ⁻¹'
          AlgebraicCurve.placesOf cX W.U0)
          ((AlgebraicCurve.Place.restrictAlong φα hφα) ⁻¹' AlgebraicCurve.placesOf cX W.U1)
          (0 : AlgebraicCurve.Divisor K Y.functionField)),
        z = Submodule.Quotient.mk sr ∧
        AlgebraicCurve.cechH1ToH1 (AlgebraicCurve.preimage_restrictAlong_union_eq_univ φα hφα hW) 0
          x' =
          AlgebraicCurve.cechH1ToH1 (AlgebraicCurve.preimage_restrictAlong_union_eq_univ φβ hφβ hW)
            0
            (AlgebraicCurve.cechH1.pullbackAlong φβ hφβ _ _
              (Submodule.Quotient.mk ⟨(X.germToFunctionField (W.U0 ⊓ W.U1)).hom s, hsr⟩)) ∧
        AlgebraicCurve.cechH1ToH1 hW 0
            (Submodule.Quotient.mk ⟨(X.germToFunctionField (W.U0 ⊓ W.U1)).hom sr, hsrr⟩) =
          AlgebraicCurve.cechH1ToH1 hW 0 (AlgebraicCurve.cechH1.traceAlong φα hφα htrα _ _ x') := by
  intro _ φα φβ ha hb ia ib ht cov hs
  let := (baseToFunctionField cX).toAlgebra
  let := (baseToFunctionField y).toAlgebra
  let p := pullback.fst cX (specMap K K)
  let d := pullback.snd cX (specMap K K)
  let := (baseToFunctionField d).toAlgebra
  let V := W.pullback cX K
  let j := HomOver.baseChange W cX K
  have id : specMap K K = 𝟙 _ := by
    rw [specMap, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  have : IsIso (specMap K K) := id.symm ▸ inferInstanceAs (IsIso (𝟙 (Spec (.of K))))
  have : IsIso (pullback.fst cX (specMap K K)) :=
    (IsPullback.of_hasPullback cX (specMap K K)).isIso_fst_of_isIso
  have hp : p ≫ cX = d :=
    pullback.condition.trans ((congrArg (d ≫ ·) id).trans (Category.comp_id d))
  obtain ⟨e, ie, generic, opens⟩ := coordinates cX d p hp
  have α := factor p πα₁ e generic φα (by rw [show πα₁ ≫ p = πα from hα₁, ha])
  have β := factor p πβ₁ e generic φβ (by rw [show πβ₁ ≫ p = πβ from hβ₁, hb])
  have A : placesOf d V.U0 = Place.restrictAlong e.toAlgHom ie ⁻¹' placesOf cX W.U0 := opens _
  have B : placesOf d V.U1 = Place.restrictAlong e.toAlgHom ie ⁻¹' placesOf cX W.U1 := opens _
  have cover : placesOf d V.U0 ∪ placesOf d V.U1 = Set.univ := by
    rw [A, B]
    exact preimage_restrictAlong_union_eq_univ _ _ cov
  obtain ⟨⟨x, hx⟩⟩ := ‹Nonempty (W.U0 ⊓ W.U1 : X.Opens)›
  obtain ⟨x', rfl⟩ := p.homeomorph.surjective x
  have : Nonempty (V.U0 ⊓ V.U1 : (Limits.pullback cX (specMap K K)).Opens) := ⟨⟨x', hx⟩⟩
  have germ (a : (W.cover cX).A01) :
      (Limits.pullback cX (specMap K K)).germToFunctionField (V.U0 ⊓ V.U1) (j.map01 a) =
        e (X.germToFunctionField (W.U0 ⊓ W.U1) a) := by
    unfold j
    rw [baseChange_map01_apply]
    exact (DFunLike.congr_fun (@Scheme.Hom.functionFieldMap_comp_germToFunctionField
      _ _ _ _ p p.denseRange_of_isOpenImmersion (W.U0 ⊓ W.U1) inferInstance
      ⟨⟨x', hx⟩⟩) a).symm.trans
      (DFunLike.congr_fun generic _).symm
  obtain ⟨b, bmem, u, zval, pull, push⟩ := hcore _ _ α β (integral e φα ia) (integral e φβ ib)
    (transport e φα ia ht) cover (germToFunctionField_inf_mem_lSpaceOn_inter_placesOf d _ _ _)
  obtain ⟨a, za, rfl⟩ := descend cX W hp z b zval
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ u
  have left := reindex e ie φα ia A
  have right := reindex e ie φα ia B
  have reg : f.val ∈ lSpaceOn (Place.restrictAlong φα ia ⁻¹' placesOf cX W.U0 ∩
      Place.restrictAlong φα ia ⁻¹' placesOf cX W.U1) (0 : Divisor K Y.functionField) := by
    rw [← left, ← right]
    exact f.property
  have amem := germToFunctionField_inf_mem_lSpaceOn_inter_placesOf cX W.U0 W.U1 a
  refine ⟨a, amem, Submodule.Quotient.mk ⟨f.val, reg⟩, za, ?_, ?_⟩
  · rw [cechH1.pullbackAlong_mk] at pull ⊢
    refine Eq.trans ?_ (pull.trans ?_)
    · exact (compareClass left right (x := f) (y := ⟨f.val, reg⟩) rfl).symm
    apply compareClass (reindex e ie φβ ib A) (reindex e ie φβ ib B)
    rw [lSpaceOnZero.coe_pullbackAlong_apply, lSpaceOnZero.coe_pullbackAlong_apply]
    exact congrArg φβ ((congrArg e.symm (germ s)).trans (e.symm_apply_apply _))
  · rw [cechH1.traceAlong_mk] at push ⊢
    apply cechH1ToH1_mk_eq_of_cechH1ToH1_pullbackAlong_mk_eq e.toAlgHom ie e.bijective
    rw [cechH1.pullbackAlong_mk, cechH1.pullbackAlong_mk]
    refine Eq.trans ?_ (push.trans ?_)
    · symm
      apply compareClass A B
      exact germ a
    apply compareClass A B
    exact changeTrace e φα f.val

end AlgebraicCurve
