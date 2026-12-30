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
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Tactic.Abel
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Presheaf
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.RingTheory.Localization.RationalLocalization
public import Nyll.AlgebraicCurves.Geometry.Deformation.RigKerDualNumber
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.StageHom
public import Nyll.JacobianVarieties.Picard.Deformation.PicDualNumberDeformationClassSpec
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineOpenCoverH1BaseChange
public import Nyll.JacobianVarieties.Picard.Deformation.PicardRepresentabilityKerPointsToRigKerBijective
public import Nyll.JacobianVarieties.Picard.Deformation.PicardRepresentabilityKerPointsToRigKerMul
public import Nyll.JacobianVarieties.Picard.GroupLaw.PicardRepresentabilityKerPointsMulMemCompMem
public import Nyll.JacobianVarieties.Picard.Deformation.DeformationClass
public import Nyll.JacobianVarieties.Picard.Deformation.DeformationClassInjective
public import Nyll.JacobianVarieties.Picard.Deformation.DeformationClassMapMul
public import Nyll.JacobianVarieties.Picard.Deformation.DeformationClassNatural
public import Nyll.JacobianVarieties.Picard.Deformation.DeformationClassSurjective
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverH1baseChangeMapSurjectiveEqIff
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPresheaf
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup
public import Nyll.JacobianVarieties.Picard.Representability.RepresentsRelSubPicKerPoints
public import Nyll.JacobianVarieties.Picard.Deformation.PicardDeformationKernelNaturality

/-! Surjectivity on fibres after base change of the Picard kernel. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

open GoodReductionJacobian Scheme.TwoAffineOpenCover

/-- Describe fibres of the coefficient map directly on the two groups used to
classify infinitesimal points. -/
private theorem stage_fibres {R : Type u} [CommRing R] {X : Scheme.{u}} (c : X ⟶ Spec (.of R))
    (V : X.TwoAffineOpenCover) (A : Type u) [CommRing A] [Algebra R A]
    (surj : Function.Surjective (algebraMap R A)) (q : ℕ)
    (hq : RingHom.ker (algebraMap R A) = Ideal.span {(q : R)}) :
    let F := V.H1stageMap c (Algebra.ofId R A)
    Function.Surjective F ∧ ∀ x y, F x = F y ↔ ∃ z, y = x + q • z := by
  intro F
  obtain ⟨onto, ker⟩ := V.H1baseChangeMap_surjective_and_eq_iff_of_surjective c A surj
  have rep := (V.H1baseChangeMap_surjective_and_eq_iff_of_surjective c R (fun t => ⟨t, rfl⟩)).1
  have comp (t) : F (V.H1baseChangeMap c R t) = V.H1baseChangeMap c A t :=
    V.H1stageMap_H1baseChangeMap c (Algebra.ofId R A) t
  refine ⟨fun y => ?_, fun x y => ?_⟩
  · obtain ⟨t, rfl⟩ := onto y
    exact ⟨_, comp t⟩
  · constructor
    · obtain ⟨s, rfl⟩ := rep x
      obtain ⟨t, rfl⟩ := rep y
      intro eq
      have mem := (ker t s).mp ((comp t).symm.trans (eq.symm.trans (comp s)))
      rw [hq, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at mem
      obtain ⟨v, _, hv⟩ := mem
      refine ⟨V.H1baseChangeMap c R v, ?_⟩
      rw [Nat.cast_smul_eq_nsmul] at hv
      rw [← map_nsmul, ← map_add, hv, add_comm s, sub_add_cancel]
    · rintro ⟨z, rfl⟩
      have zero : (Algebra.ofId R A).toRingHom (q : R) = 0 := by
        change algebraMap R A (q : R) = 0
        rw [← RingHom.mem_ker, hq]
        exact Ideal.mem_span_singleton_self _
      rw [map_add, ← Nat.cast_smul_eq_nsmul R, map_smulₛₗ, zero, zero_smul, add_zero]

theorem RepresentsRelSubPic.kerPoints_baseChange_surjective_and_fibre
    {R : Type u} [CommRing R]
    {X : Scheme.{u}} (c : X ⟶ Spec (.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 _) c)
    (D : RelativePic0Designation R c)
    (hD : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (𝒱 : X.TwoAffineOpenCover)
    (A : Type u) [CommRing A] [Algebra R A] (hA : Function.Surjective (algebraMap R A))
    (q : ℕ) (hq : RingHom.ker (algebraMap R A) = Ideal.span {(q : R)}) :
    let L : RelativeGroupLaw R D.toBase := RepresentsRelSubPic.relativeGroupLaw (P :=
      algEquivZeroGroupCut c ε) hD
    let tR : Spec (.of (DualNumber R)) ⟶ Spec (.of R) :=
      specMap R (DualNumber R)
    let tA : Spec (.of (DualNumber A)) ⟶ Spec (.of R) :=
      specMap R (DualNumber A)
    let σ : Spec (.of (DualNumber A)) ⟶ Spec (.of (DualNumber R)) :=
      (RelPicard.LFP.stageHom R (DualNumber.lift ⟨(Algebra.ofId R (DualNumber A), DualNumber.eps),
      DualNumber.eps_mul_eps, fun _ => Commute.all _ _⟩)).val
    (∀ x : SchemeHomOver tR D.toBase,
        dualNumberReduction R R ≫ x.val = (L.one (specMap R R)).val →
          dualNumberReduction R A ≫ (σ ≫ x.val) = (L.one (specMap R A)).val) ∧
    (∀ x y : SchemeHomOver tR D.toBase,
        σ ≫ (L.mul tR x y).val =
          (L.mul tA ⟨σ ≫ x.val, by
                rw [Category.assoc, x.property]
                exact (RelPicard.LFP.stageHom R (DualNumber.lift ⟨(Algebra.ofId R (DualNumber A),
                  DualNumber.eps), DualNumber.eps_mul_eps, fun _ => Commute.all _ _⟩)).property⟩
            ⟨σ ≫ y.val, by
                rw [Category.assoc, y.property]
                exact (RelPicard.LFP.stageHom R (DualNumber.lift ⟨(Algebra.ofId R (DualNumber A),
                  DualNumber.eps), DualNumber.eps_mul_eps,
                    fun _ => Commute.all _ _⟩)).property⟩).val) ∧
    (∀ (φ : SchemeHomOver D.toBase D.toBase) (x : SchemeHomOver tR D.toBase),
      σ ≫ (x.val ≫ φ.val) = (σ
      ≫ x.val) ≫ φ.val) ∧
    (∀ y : SchemeHomOver tA D.toBase,
        dualNumberReduction R A ≫ y.val = (L.one (specMap R A)).val →
          ∃ x : SchemeHomOver tR D.toBase,
            dualNumberReduction R R ≫ x.val = (L.one (specMap R R)).val ∧ σ ≫
              x.val = y.val) ∧
    (∀ x x' : SchemeHomOver tR D.toBase,
        dualNumberReduction R R ≫ x.val = (L.one (specMap R R)).val →
        dualNumberReduction R R ≫ x'.val = (L.one (specMap R R)).val →
          (σ ≫ x.val = σ ≫ x'.val ↔
            ∃ z : SchemeHomOver tR D.toBase,
              dualNumberReduction R R ≫ z.val = (L.one (specMap R R)).val ∧
                x' = L.mul tR x (L.nsmul tR q z))) := by
  intro L tR tA σ
  let K := {x : SchemeHomOver tR D.toBase //
    dualNumberReduction R R ≫ x.val = (L.one (specMap R R)).val}
  let K' := {x : SchemeHomOver tA D.toBase //
    dualNumberReduction R A ≫ x.val = (L.one (specMap R A)).val}
  obtain ⟨d, hd⟩ := exists_isDeformationClassMap c ε R 𝒱
  obtain ⟨d', hd'⟩ := exists_isDeformationClassMap c ε A 𝒱
  obtain ⟨bij, unit, product, mem, nat⟩ :=
    hD.deformationClass_kerPoints_bijective_additive_natural R hd
  let e : K ≃ H1StructureSheaf c R 𝒱 := Equiv.ofBijective _ bij
  let e' : K' ≃ H1StructureSheaf c A 𝒱 := Equiv.ofBijective _
    (hD.deformationClass_kerPoints_bijective_additive_natural A hd').1
  let g := Algebra.ofId R A
  have val : (LFP.stageHom R (dualStage g)).val = σ := by
    have same : dualStage g = DualNumber.lift
        ⟨(Algebra.ofId R (DualNumber A), DualNumber.eps),
          DualNumber.eps_mul_eps, fun _ => Commute.all _ _⟩ :=
      DualNumber.algHom_ext (by
        rw [dualStage, DualNumber.lift_apply_eps, DualNumber.lift_apply_eps])
    rw [same]
  let lift : K → K' := fun x =>
    ⟨postComp x.val (LFP.stageHom R (dualStage g)), mem A g x.val x.property⟩
  have lift_eq (x : K) : (lift x).val.val = σ ≫ x.val.val := congrArg (· ≫ x.val.val) val
  have lift_map (x : K) : e' (lift x) = 𝒱.H1stageMap c g (e x) :=
    nat A hd' g x (mem A g x.val x.property)
  have mult (x y : K) : ∃ z : K, z.val = L.mul tR x.val y.val ∧ e z = e x + e y := by
    have hz := (hD.kerPoints_mul_mem_and_comp_mem R).1 x.val y.val x.property y.property
    exact ⟨⟨_, hz⟩, rfl, product x y hz⟩
  have times (n : ℕ) (x : K) : ∃ z : K, z.val = L.nsmul tR n x.val ∧ e z = n • e x := by
    induction n with
    | zero =>
      have hz := congrArg Subtype.val (L.one_natural _ _ _ (dualNumberReduction_comp_specMap R R))
      exact ⟨⟨_, hz⟩, rfl, (unit hz).trans (zero_smul ℕ (e x)).symm⟩
    | succ n ih =>
      obtain ⟨a, ha, ea⟩ := ih
      obtain ⟨b, hb, eb⟩ := mult a x
      exact ⟨b, hb.trans (congrArg (fun z => L.mul tR z x.val) ha),
        by rw [eb, ea, succ_nsmul]⟩
  obtain ⟨surj, iff_fibre⟩ := stage_fibres c 𝒱 A hA q hq
  refine ⟨?_, ?_, fun _ _ => (Category.assoc _ _ _).symm, ?_, ?_⟩
  · intro x hx
    rw [← val]
    exact mem A g x hx
  · intro x y
    have baseEq : σ ≫ tR = tA := by
      rw [← val]
      exact (LFP.stageHom R (dualStage g)).property
    exact congrArg Subtype.val (L.mul_natural tR tA σ baseEq x y)
  · intro y hy
    obtain ⟨a, ha⟩ := surj (e' ⟨y, hy⟩)
    obtain ⟨x, rfl⟩ := e.surjective a
    have eq : lift x = ⟨y, hy⟩ := e'.injective ((lift_map x).trans ha)
    exact ⟨x.val, x.property, (lift_eq x).symm.trans (congrArg (fun z : K' => z.val.val) eq)⟩
  · intro x y hx hy
    let a : K := ⟨x, hx⟩
    let b : K := ⟨y, hy⟩
    have same : σ ≫ x.val = σ ≫ y.val ↔ lift a = lift b := by
      rw [← lift_eq a, ← lift_eq b]
      exact ⟨fun h => Subtype.ext (Subtype.ext h), congrArg (fun z : K' => z.val.val)⟩
    rw [same, ← e'.injective.eq_iff, lift_map, lift_map, iff_fibre]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨z, rfl⟩ := e.surjective w
      obtain ⟨u, hu, eu⟩ := times q z
      obtain ⟨v, hv, ev⟩ := mult a u
      have eq : b = v := e.injective (by rw [hw, ev, eu])
      exact ⟨z.val, z.property, (congrArg Subtype.val eq).trans
        (hv.trans (congrArg (L.mul tR x) hu))⟩
    · rintro ⟨z, hz, h⟩
      obtain ⟨u, hu, eu⟩ := times q ⟨z, hz⟩
      obtain ⟨v, hv, ev⟩ := mult a u
      have eq : b = v := Subtype.ext (h.trans ((congrArg (L.mul tR x) hu.symm).trans hv.symm))
      exact ⟨e ⟨z, hz⟩, by rw [eq, ev, eu]⟩

end AlgebraicGeometry.RelPicard
