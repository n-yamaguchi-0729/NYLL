/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.RelativePic0DesignationBaseChange
public import Nyll.AlgebraicCurves.Geometry.Deformation.RigKerDualNumberBaseTransport
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.JacobianVarieties.Picard.GroupLaw.BaseChangeRelativeGroupLawMulCompat
import Nyll.JacobianVarieties.Picard.GroupLaw.RelativeGroupLawBaseChangeEq

/-! # Reduction of a rigidified kernel point after base change -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

open GoodReductionJacobian SmoothProperCurve

namespace RigKerDualNumber

theorem existsUnique_kerPoint_baseChange_comp_fst_eq
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
    (ε : SchemeHomOver (𝟙 _) c)
    (D : RelativePic0Designation R c) (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D)
    (R' : Type u) [CommRing R'] [Algebra R R']
    (h' : RepresentsRelSubPic (baseChange R c R') (sectionBaseChange R' ε)
      (algEquivZeroCut (baseChange R c R') (sectionBaseChange R' ε)) (D.baseChange R'))
    (hP : Nonempty (h'.poincare.L ≅ (BaseChange.ofR c ε R'
      (h.poincare.pullbackAlong ⟨pullback.fst D.toBase (specMap R R'), pullback.condition⟩)).L))
    (B : Type u) [CommRing B] [Algebra R' B] [Algebra R B] [IsScalarTower R R' B]
    (x : { x : SchemeHomOver (specMap R (DualNumber B)) D.toBase //
      dualNumberReduction R B ≫ x.val =
        ((RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h).one
          (specMap R B)).val })
    : ∃! x' : { x' : SchemeHomOver (specMap R' (DualNumber B)) (D.baseChange R').toBase //
      dualNumberReduction R' B ≫ x'.val =
        ((RepresentsRelSubPic.relativeGroupLaw
          (P := algEquivZeroGroupCut (baseChange R c R') (sectionBaseChange R' ε)) h').one
          (specMap R' B)).val },
      x'.val.val ≫ pullback.fst D.toBase (specMap R R') = x.val.val := by
  let b := specMap R R'
  let t := specMap R' (DualNumber B)
  let e := RelativeGroupLaw.pullbackPoints b D.toBase t
  obtain ⟨z, hz⟩ := e.surjective (SchemeHomOver.castBase (tower_dualNumber R' B) x.val)
  have proj : z.val ≫ pullback.fst D.toBase b = x.val.val := congrArg Subtype.val hz
  refine ⟨⟨z, ?_⟩, proj, fun w hw => Subtype.ext (e.injective (Eq.trans ?_ hz.symm))⟩
  · rw [relativeGroupLaw_baseChange_eq R c ε D h R' h' hP]
    let L := h.relativeGroupLaw (P := algEquivZeroGroupCut c ε)
    let unit := (L.baseChange b).one (specMap R' B)
    apply pullback.hom_ext
    · erw [Category.assoc, proj]
      have hunit : unit.val ≫ pullback.fst D.toBase b =
          (L.one (specMap R' B ≫ b)).val :=
        congrArg Subtype.val (L.baseChangePointToBase_one b (specMap R' B))
      exact x.property.trans ((congrArg Subtype.val (L.one_castBase (tower_base R' B))).trans
        hunit.symm)
    · erw [Category.assoc, show z.val ≫ pullback.snd D.toBase b = t from z.property]
      exact (dualNumberReduction_comp_specMap R' B).trans unit.property.symm
  · exact Subtype.ext hw

end RigKerDualNumber

end AlgebraicGeometry.RelPicard
