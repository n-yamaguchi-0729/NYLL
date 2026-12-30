/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroGroupCut
public import Nyll.AlgebraicCurves.Geometry.Picard.RelSubPic.Group
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Basic
public import Nyll.SchemeTheory.GroupSchemes.RelativeGroupLaw.Kernel
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.SchemeTheory.RingTheory.Localization.RationalLocalization
public import Nyll.AlgebraicCurves.Geometry.Deformation.RigKerDualNumber

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicGroup
public import Nyll.JacobianVarieties.Picard.Representability.RepresentsRelSubPicKerPoints

/-! # Restriction and endomorphisms on the kernel of reduction -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra GoodReductionJacobian AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

namespace JacobianVarieties.Picard.Proofs.KernelPointMultiplication
namespace GoodReductionJacobian.RelativeGroupLaw

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of R)}
  (L : RelativeGroupLaw R f)
  {T T₀ : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {t₀ : T₀ ⟶ Spec (CommRingCat.of R)}
  (r : T₀ ⟶ T) (hr : r ≫ t = t₀)

include hr in
theorem comp_mul_eq_one_of_comp_eq_one (x y : SchemeHomOver t f)
    (hx : r ≫ x.val = (L.one t₀).val) (hy : r ≫ y.val = (L.one t₀).val) :
    r ≫ (L.mul t x y).val = (L.one t₀).val := by
  let _ := L.pointGroup t
  let _ := L.pointGroup t₀
  let reduce := L.restrictionHom t t₀ r hr
  have a : reduce x = 1 := Subtype.ext hx
  have b : reduce y = 1 := Subtype.ext hy
  have both : reduce (x * y) = 1 := by rw [map_mul, a, b, one_mul]
  exact congrArg Subtype.val both

theorem hom_one (φ : SchemeHomOver f f)
    (hφ : ∀ {S : Scheme.{u}} (s : S ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver s f),
      NeronModelInfra.schemeHomOverComp (L.mul s x y) φ =
        L.mul s (NeronModelInfra.schemeHomOverComp x φ) (NeronModelInfra.schemeHomOverComp y φ))
    {S : Scheme.{u}} (s : S ⟶ Spec (CommRingCat.of R)) :
    NeronModelInfra.schemeHomOverComp (L.one s) φ = L.one s := by
  let _ := L.pointGroup s
  let action : SchemeHomOver s f →* SchemeHomOver s f :=
    MonoidHom.mk' (fun x => NeronModelInfra.schemeHomOverComp x φ) (hφ s)
  exact map_one action

theorem comp_comp_hom_eq_one_of_comp_eq_one (φ : SchemeHomOver f f)
    (hφ : ∀ {S : Scheme.{u}} (s : S ⟶ Spec (CommRingCat.of R)) (x y : SchemeHomOver s f),
      NeronModelInfra.schemeHomOverComp (L.mul s x y) φ =
        L.mul s (NeronModelInfra.schemeHomOverComp x φ) (NeronModelInfra.schemeHomOverComp y φ))
    (x : SchemeHomOver t f) (hx : r ≫ x.val = (L.one t₀).val) :
    r ≫ (x.val ≫ φ.val) = (L.one t₀).val :=
  (Category.assoc r x.val φ.val).symm.trans
    ((congrArg (· ≫ φ.val) hx).trans (congrArg Subtype.val (hom_one L φ hφ t₀)))

end GoodReductionJacobian.RelativeGroupLaw
end JacobianVarieties.Picard.Proofs.KernelPointMultiplication

open
  JacobianVarieties.Picard.Proofs.KernelPointMultiplication.GoodReductionJacobian.RelativeGroupLaw
in
theorem _root_.AlgebraicGeometry.RelPicard.RepresentsRelSubPic.kerPoints_mul_mem_and_comp_mem
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (.of R)}
    {ε : SchemeHomOver (𝟙 (Spec (.of R))) c} {D : RelativePic0Designation R c}
    (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) (A : Type u) [CommRing A] [Algebra R A] :
    let L := RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c ε) h
    let tε := Scheme.TwoAffineOpenCover.specMap R (DualNumber A)
    let t₀ := Scheme.TwoAffineOpenCover.specMap R A
    (∀ x y : SchemeHomOver tε D.toBase,
        dualNumberReduction R A ≫ x.val = (L.one t₀).val →
          dualNumberReduction R A ≫ y.val = (L.one t₀).val →
          dualNumberReduction R A ≫ (L.mul tε x y).val = (L.one t₀).val) ∧
    (∀ (φ : SchemeHomOver D.toBase D.toBase),
        (∀ {T : Scheme.{u}} (s : T ⟶ Spec (.of R)) (x y : SchemeHomOver s D.toBase),
          NeronModelInfra.schemeHomOverComp (L.mul s x y) φ =
            L.mul s (NeronModelInfra.schemeHomOverComp x φ)
              (NeronModelInfra.schemeHomOverComp y φ)) →
        ∀ x : SchemeHomOver tε D.toBase, dualNumberReduction R A ≫ x.val = (L.one t₀).val →
          dualNumberReduction R A ≫ (x.val ≫ φ.val) = (L.one t₀).val) := by
  intro L tε t₀
  constructor
  · exact comp_mul_eq_one_of_comp_eq_one L (dualNumberReduction R A)
      (dualNumberReduction_comp_specMap R A)
  · exact fun φ hφ => comp_comp_hom_eq_one_of_comp_eq_one L (dualNumberReduction R A) φ hφ
