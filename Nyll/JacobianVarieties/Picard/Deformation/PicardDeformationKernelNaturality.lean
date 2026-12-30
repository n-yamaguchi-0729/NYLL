/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Nyll.AlgebraicCurves.Geometry.Deformation.RigKerDualNumber
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.StageHom
public import Nyll.JacobianVarieties.Picard.Deformation.PicDualNumberDeformationClassSpec
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineOpenCoverH1BaseChange
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.JacobianVarieties.Picard.Deformation.PicardRepresentabilityKerPointsToRigKerBijective
public import Nyll.JacobianVarieties.Picard.Deformation.PicardRepresentabilityKerPointsToRigKerMul
public import Nyll.JacobianVarieties.Picard.GroupLaw.PicardRepresentabilityKerPointsMulMemCompMem
public import Nyll.JacobianVarieties.Picard.Deformation.DeformationClassInjective
public import Nyll.JacobianVarieties.Picard.Deformation.DeformationClassMapMul
public import Nyll.JacobianVarieties.Picard.Deformation.DeformationClassNatural
public import Nyll.JacobianVarieties.Picard.Deformation.DeformationClassSurjective
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf
public import Nyll.JacobianVarieties.Picard.Representability.RepresentsRelSubPicKerPoints
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver

/-! Naturality of the Picard deformation kernel. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

open GoodReductionJacobian Scheme.TwoAffineOpenCover

section

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- Extend a map of coefficient algebras to dual numbers. -/
noncomputable abbrev dualStage (g : A →ₐ[R] B) : DualNumber A →ₐ[R] DualNumber B :=
  DualNumber.lift ⟨((IsScalarTower.toAlgHom R B (DualNumber B)).comp g, DualNumber.eps),
    DualNumber.eps_mul_eps, fun _ => Commute.all _ _⟩

/-- Taking constant coefficients commutes with extension of scalars. -/
theorem dualStage_reduction (g : A →ₐ[R] B) :
    dualNumberReduction R B ≫ (LFP.stageHom R (dualStage g)).val =
      (LFP.stageHom R g).val ≫ dualNumberReduction R A := by
  have eq : CommRingCat.ofHom (dualStage g).toRingHom ≫
      CommRingCat.ofHom (TrivSqZeroExt.fstHom R B B).toRingHom =
      CommRingCat.ofHom (TrivSqZeroExt.fstHom R A A).toRingHom ≫ CommRingCat.ofHom g.toRingHom := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun z => ?_
    change TrivSqZeroExt.fst (dualStage g z) = g z.fst
    rw [dualStage, DualNumber.lift_apply_apply]
    change TrivSqZeroExt.fst (TrivSqZeroExt.inl (g z.fst) +
      TrivSqZeroExt.inl (g z.snd) * (DualNumber.eps : DualNumber B)) = _
    rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, DualNumber.fst_eps, mul_zero, add_zero,
      TrivSqZeroExt.fst_inl]
  exact (Spec.map_comp _ _).symm.trans ((congrArg Spec.map eq).trans (Spec.map_comp _ _))

end

theorem RepresentsRelSubPic.deformationClass_kerPoints_bijective_additive_natural
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
    {ε : SchemeHomOver (𝟙 _) c} {D : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) {𝒱 : C.TwoAffineOpenCover}
    (A : Type u) [CommRing A] [Algebra R A]
    {δ : RigKerDualNumber c ε A → H1StructureSheaf c A 𝒱} (hδ : IsDeformationClassMap c ε A 𝒱 δ) :
    let L : RelativeGroupLaw R D.toBase := RepresentsRelSubPic.relativeGroupLaw (P :=
      algEquivZeroGroupCut c ε) h
    Function.Bijective (fun x => δ (h.kerPointsToRigKer A x)) ∧
    (∀ h1, δ (h.kerPointsToRigKer A ⟨L.one (specMap R (DualNumber A)), h1⟩) = 0) ∧
    (∀ (x y : {x : SchemeHomOver (specMap R (DualNumber A)) D.toBase //
          dualNumberReduction R A ≫ x.val = (L.one (specMap R A)).val}) (hxy),
        δ (h.kerPointsToRigKer A ⟨L.mul _ x.val y.val, hxy⟩) =
          δ (h.kerPointsToRigKer A x) + δ (h.kerPointsToRigKer A y)) ∧
    (∀ (A' : Type u) [CommRing A'] [Algebra R A'] (g : A →ₐ[R] A')
        (x : SchemeHomOver (specMap R (DualNumber A)) D.toBase),
        dualNumberReduction R A ≫ x.val = (L.one (specMap R A)).val →
        dualNumberReduction R A' ≫ ((LFP.stageHom R (DualNumber.lift
            ⟨((IsScalarTower.toAlgHom R A' (DualNumber A')).comp g, DualNumber.eps),
              DualNumber.eps_mul_eps, fun _ => Commute.all _ _⟩)).val ≫ x.val) = (L.one (specMap R
                A')).val) ∧
    (∀ (A' : Type u) [CommRing A'] [Algebra R A'] {δ' : RigKerDualNumber c ε A' → H1StructureSheaf
      c A' 𝒱}
        (_ : IsDeformationClassMap c ε A' 𝒱 δ') (g : A →ₐ[R] A')
        (x : {x : SchemeHomOver (specMap R (DualNumber A)) D.toBase //
          dualNumberReduction R A ≫ x.val = (L.one (specMap R A)).val}) (hx'),
        δ' (h.kerPointsToRigKer A' ⟨GoodReductionJacobian.schemeHomOverComp
            (LFP.stageHom R (DualNumber.lift
              ⟨((IsScalarTower.toAlgHom R A' (DualNumber A')).comp g, DualNumber.eps),
                DualNumber.eps_mul_eps, fun _ => Commute.all _ _⟩)).val
            (LFP.stageHom R (DualNumber.lift
              ⟨((IsScalarTower.toAlgHom R A' (DualNumber A')).comp g, DualNumber.eps),
                DualNumber.eps_mul_eps, fun _ => Commute.all _ _⟩)).property x.val, hx'⟩) =
          𝒱.H1stageMap c g (δ (h.kerPointsToRigKer A x))) := by
  intro L
  have additive := h.kerPointsToRigKer_mul A
  refine ⟨(show Function.Bijective δ from ⟨hδ.injective, hδ.surjective⟩).comp
    (h.kerPointsToRigKer_bijective A), ?_, ?_, ?_, ?_⟩
  · intro h1
    let z : {x : SchemeHomOver (specMap R (DualNumber A)) D.toBase //
        dualNumberReduction R A ≫ x.val = (L.one (specMap R A)).val} := ⟨L.one _, h1⟩
    have hz := (h.kerPoints_mul_mem_and_comp_mem A).1 z.val z.val z.property z.property
    have idempotent : (⟨L.mul _ z.val z.val, hz⟩ : {x : SchemeHomOver
        (specMap R (DualNumber A)) D.toBase //
        dualNumberReduction R A ≫ x.val = (L.one (specMap R A)).val}) = z :=
      Subtype.ext (L.one_mul _ z.val)
    have e := (congrArg δ (additive z z hz)).trans (hδ.map_mul _ _)
    rw [idempotent] at e
    exact add_left_cancel (e.symm.trans (add_zero _).symm)
  · intro x y hxy
    exact (congrArg δ (additive x y hxy)).trans (hδ.map_mul _ _)
  · intro B _ _ g x hx
    change dualNumberReduction R B ≫ ((LFP.stageHom R (dualStage g)).val ≫ x.val) = _
    rw [← Category.assoc, dualStage_reduction, Category.assoc, hx]
    exact congrArg Subtype.val (L.one_natural _ _ _ (LFP.stageHom R g).property)
  · intro B _ _ δ' hδ' g x hy
    let p := LFP.stageHom R (dualStage g)
    exact hδ.natural hδ' g (h.kernelRepresentative A x.val x.property)
      (h.kernelRepresentative B (postComp x.val p) hy)
      ⟨h.poincare.pullbackAlongPullbackAlongIso x.val p⟩

end AlgebraicGeometry.RelPicard
