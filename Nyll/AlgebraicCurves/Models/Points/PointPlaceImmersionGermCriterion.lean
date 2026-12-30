/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Models.Construction.Basic

import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Nyll.AlgebraicCurves.Models.Divisors.StalkModulusComparison
import Nyll.AlgebraicCurves.Models.FunctionFields.FunctionFieldGermPointResidue
import Nyll.AlgebraicCurves.Models.Points.FieldEquivSymmMemEvalAtPointPlaceEqStalkClosedPointTo
import Nyll.AlgebraicCurves.Places.Evaluation.EvalAtMapEqComapEq
import Nyll.SchemeTheory.FunctionFields.AffineFunctionFieldNaturality

/-! # Determining a point by its chart residues after a closed immersion

The chart can be evaluated on the local ring of the proposed point.
The generic image belongs to the closed model, hence so does the whole
local spectrum. Separatedness of the model identifies this lift.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

namespace AlgebraicCurve.CurveModel

private theorem agreeThroughClosed {A T X Y : Scheme.{u}} [IsReduced T] [X.IsSeparated]
    (i : A ⟶ T) [IsDominant i] (h : X ⟶ Y) [IsClosedImmersion h]
    (p : T ⟶ X) (q : T ⟶ Y) (same : i ≫ q = (i ≫ p) ≫ h) : q = p ≫ h := by
  have : IsSchemeTheoreticallyDominant i := IsSchemeTheoreticallyDominant.of_isDominant i
  have bound := Scheme.Hom.le_ker_comp (i ≫ p) h
  rw [← same, Scheme.Hom.ker_comp, i.ker_eq_bot, Scheme.IdealSheafData.map_bot] at bound
  let t := IsClosedImmersion.lift h q bound
  have lift : t ≫ h = q := IsClosedImmersion.lift_fac h q bound
  have eq : t = p := by
    apply ext_of_isDominant i
    apply (cancel_mono h).mp
    rw [Category.assoc, lift, same]
  exact lift.symm.trans (congrArg (· ≫ h) eq)

theorem eq_pointEquivPlace_of_germ_nonunit_of_isClosedImmersion
    {R₀ : Type u} [CommRing R₀] {K : Type u} [Field K] [IsAlgClosed K] (toK : R₀ →+* K)
    {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of R₀))
    {B : Type u} [CommRing B] (ι : Spec (CommRingCat.of B) ⟶ Y) [IsOpenImmersion ι]
    {L : Type v} [Field L] [Algebra K L] (N : CurveModel K L)
    (h : N.C ⟶ pullback g (Spec.map (CommRingCat.ofHom toK))) [IsClosedImmersion h]
    (hh : h ≫ pullback.snd _ _ = N.toBase)
    (f : N.C ⟶ Y) (hf : h ≫ pullback.fst _ _ = f)
    [Nonempty (Scheme.Opens.toScheme (f ⁻¹ᵁ (ι ''ᵁ ⊤)))]
    (z : {q : Spec (CommRingCat.of K) ⟶ N.C // q ≫ N.toBase = 𝟙 _}) (β : B →+* K)
    (hz : z.val ≫ f = Spec.map (CommRingCat.ofHom β) ≫ ι)
    (Q : Place K L)
    (hQ : ∀ b : B, N.ffEquiv.symm (N.C.germToFunctionField (f ⁻¹ᵁ (ι ''ᵁ ⊤))
        ((f.app (ι ''ᵁ ⊤)).hom ((ι.appIso ⊤).inv ((Scheme.ΓSpecIso (CommRingCat.of B)).inv b)))) -
      algebraMap K L (β b) ∈ Q.toValuationSubring.nonunits) :
    Q = N.pointEquivPlace z := by
  obtain ⟨p, rfl⟩ := N.pointEquivPlace.surjective Q
  let x := pointEquivClosedPoint N.toBase p
  let A := N.C.presheaf.stalk x.val
  let U := ι ''ᵁ ⊤
  let W := f ⁻¹ᵁ U
  let a : B →+* N.C.functionField :=
    (((Scheme.ΓSpecIso (.of B)).inv ≫ (ι.appIso ⊤).inv) ≫
      f.app U ≫ N.C.germToFunctionField W).hom
  have regular (b : B) : N.ffEquiv.symm (a b) ∈ (N.placeOfPoint x).toValuationSubring := by
    have diff : N.ffEquiv.symm (a b) - algebraMap K L (β b) ∈
        (N.placeOfPoint x).toValuationSubring :=
      (N.placeOfPoint x).toValuationSubring.nonunits_le (hQ b)
    simpa only [sub_add_cancel] using add_mem diff ((N.placeOfPoint x).algebraMap_mem' (β b))
  let lift : B →+* A :=
    (N.stalkValuationEquiv x).symm.toRingHom.comp
      ((N.ffEquiv.symm.toRingHom.comp a).codRestrict
        (N.placeOfPoint x).toValuationSubring regular)
  have read (b : B) : N.ffEquiv.symm (algebraMap A N.C.functionField (lift b)) =
      N.ffEquiv.symm (a b) :=
    congrArg Subtype.val ((N.stalkValuationEquiv x).apply_symm_apply
      (⟨N.ffEquiv.symm (a b), regular b⟩ : (N.placeOfPoint x).toValuationSubring))
  have res : CommRingCat.ofHom lift ≫ Scheme.stalkClosedPointTo p.val = CommRingCat.ofHom β := by
    ext b
    have eval := (N.ffEquiv_symm_mem_and_evalAt_pointEquivPlace_eq_stalkClosedPointTo
      p (lift b)).choose_spec.2
    change (N.pointEquivPlace p).evalAt
      (N.ffEquiv.symm (algebraMap A N.C.functionField (lift b))) = _ at eval
    rw [read] at eval
    exact eval.symm.trans ((N.pointEquivPlace p).evalAt_eq_of_sub_mem_nonunits (hQ b))
  let j := Spec.map (CommRingCat.ofHom (algebraMap A N.C.functionField))
  have : IsDominant j := ⟨Scheme.Hom.affineSpecMap_denseRange_of_injective _
    (IsFractionRing.injective A N.C.functionField)⟩
  let r := N.C.fromSpecStalk x.val
  let t := Spec.map (CommRingCat.ofHom lift) ≫ ι
  have generic : j ≫ t = (j ≫ r) ≫ f := by
    have factor : CommRingCat.ofHom lift ≫ CommRingCat.ofHom (algebraMap A N.C.functionField) =
        CommRingCat.ofHom a := by
      ext b
      exact N.ffEquiv.symm.injective (read b)
    have point : j ≫ r = N.C.fromSpecStalk (genericPoint N.C) :=
      Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes x.val)
    obtain ⟨w⟩ := (inferInstance : Nonempty W)
    have mem : genericPoint N.C ∈ W :=
      ((genericPoint_spec N.C).mem_open_set_iff W.isOpen).mpr ⟨w.val, trivial, w.property⟩
    rw [point]
    unfold t j
    rw [← Category.assoc, ← Spec.map_comp, factor]
    exact chartStalkSquare f ι (genericPoint N.C) mem
  have base : f ≫ g = N.toBase ≫ Spec.map (CommRingCat.ofHom toK) := by
    rw [← hf, ← hh, Category.assoc, pullback.condition, Category.assoc]
  have square : t ≫ g = (r ≫ N.toBase) ≫ Spec.map (CommRingCat.ofHom toK) := by
    apply ext_of_isDominant j
    rw [← Category.assoc, generic, Category.assoc, base, Category.assoc, Category.assoc]
  let pair := pullback.lift t (r ≫ N.toBase) square
  have : N.C.IsSeparated := ⟨by rw [← terminal.comp_from N.toBase]; infer_instance⟩
  have same : pair = r ≫ h := by
    apply agreeThroughClosed j
    apply pullback.hom_ext
    · simp only [pair, Category.assoc, pullback.lift_fst, hf]
      exact generic.trans (Category.assoc _ _ _)
    · simp only [pair, Category.assoc, pullback.lift_snd, hh]
  have onChart : t = r ≫ f := by
    rw [← hf, ← Category.assoc, ← same]
    exact (pullback.lift_fst _ _ _).symm
  apply congrArg N.pointEquivPlace
  apply Subtype.ext
  apply (cancel_mono h).mp
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, hf, hz]
    have back : Spec.map (Scheme.stalkClosedPointTo p.val) ≫ r = p.val :=
      Scheme.Spec_stalkClosedPointTo_fromSpecStalk p.val
    rw [← back]
    erw [Category.assoc, ← onChart]
    unfold t
    erw [← Category.assoc, ← Spec.map_comp, res]
  · rw [Category.assoc, Category.assoc, hh, p.property, z.property]

end AlgebraicCurve.CurveModel
