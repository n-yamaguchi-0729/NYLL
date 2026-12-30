/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Iso
public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Nyll.JacobianVarieties.Picard.Deformation.PicDualNumberDeformationClassSpec
public import Nyll.AlgebraicCurves.Geometry.Deformation.RigKerDualNumberBaseTransport
public import Nyll.JacobianVarieties.Picard.Deformation.RigKerDualNumberIsFrameOnMapEqOneAddEpsMulSmul
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverHomOverIsFrameOnPullback
public import Nyll.JacobianVarieties.Picard.Deformation.DeformationClassNatural

/-! Compatibility of the deformation class with base change. -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

open SmoothProperCurve (baseChange sectionBaseChange)
open Scheme.TwoAffineOpenCover

theorem IsDeformationClassMap.apply_baseTransport_eq_H1baseChangeMap
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R)) (ε : SchemeHomOver (𝟙 (Spec
      (.of R))) c)
    (K : Type u) [CommRing K] [Algebra R K] (𝒲 : C.TwoAffineOpenCover)
    {δ : RigKerDualNumber c ε K → H1StructureSheaf c K 𝒲}
    {δ' : RigKerDualNumber (baseChange R c K) (sectionBaseChange K ε) K →
      H1StructureSheaf (baseChange R c K) K (𝒲.pullback c K)}
    (hδ : IsDeformationClassMap c ε K 𝒲 δ)
    (hδ' : IsDeformationClassMap (baseChange R c K) (sectionBaseChange K ε) K (𝒲.pullback c K) δ')
    (m : RigKerDualNumber c ε K) :
    δ' (RigKerDualNumber.baseTransport K c ε K m) =
      Scheme.TwoAffineOpenCover.H1baseChangeMap (𝒲.pullback c K) (baseChange R c K) K (δ m) := by
  induction m using Quotient.ind with
  | _ M =>
  let j := (BaseChange.κ c K (specMap K (DualNumber K))).hom
  let p := BaseTransport.idOver (RigKerDualNumber.tower_dualNumber (R := R) K K)
  let q := j ≫ baseChangeSnd c p
  let r := pullback.fst (baseChange R c K) (specMap K (DualNumber K))
  have baseEq : q ≫ pullback.snd c (specMap R (DualNumber K)) =
      pullback.snd (baseChange R c K) (specMap K (DualNumber K)) := by
    dsimp only [q, j, p]
    rw [Category.assoc, baseChangeSnd_over_test, BaseTransport.idOver_coe, Category.comp_id,
      BaseChange.κ_hom_snd]
  have proj : q ≫ (dualNumberThickening K 𝒲 c).hom = r := by
    apply pullback.hom_ext
    · rw [Category.assoc, dualNumberThickening, stage_fst]
      dsimp only [q, j, r]
      rw [Category.assoc, baseChangeSnd_over_curve, BaseChange.κ_hom_fst]
    · rw [Category.assoc, (dualNumberThickening K 𝒲 c).comm, ← Category.assoc, baseEq]
      exact (pullback.condition (f := baseChange R c K) (g := specMap K (DualNumber K))).symm
  have pre (U : C.Opens) :
      r ⁻¹ᵁ (pullback.fst c (specMap R K)) ⁻¹ᵁ U ≤
        q ⁻¹ᵁ (pullback.fst c (specMap R (DualNumber K))) ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, ← proj, Category.assoc,
      dualNumberThickening, stage_fst]
  let lift : HomOver (RingHom.id (DualNumber K)) (𝒲.pullback c (DualNumber K))
      (pullback.snd c (specMap R (DualNumber K)))
      ((𝒲.pullback c K).pullback (baseChange R c K) (DualNumber K))
      (pullback.snd (baseChange R c K) (specMap K (DualNumber K))) :=
    ⟨q, by rw [baseEq, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id], pre 𝒲.U0, pre 𝒲.U1⟩
  rw [RigKerDualNumber.baseTransport_mk]
  refine IsDeformationClassMap.pullAlong (HomOver.baseChange (𝒲.pullback c K) (baseChange R c K) K)
    lift ?_ rfl hδ hδ' M (RigKerDualNumber.baseTransportCarrier K c ε K M)
    ((Scheme.Modules.pullbackComp j (baseChangeSnd c p)).app M.val.L).symm
  exact proj.trans (stage_fst (𝒲.pullback c K) (baseChange R c K)
    (IsScalarTower.toAlgHom K K (DualNumber K))).symm

end AlgebraicGeometry.RelPicard
