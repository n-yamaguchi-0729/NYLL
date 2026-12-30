/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicBaseChange
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.IsSheafForPicardZeroPresheafFiniteFaithfullyFlat
public import Nyll.AlgebraicCurves.Geometry.Descent.FaithfullyFlatFiniteTypeGeometry

/-! # Affine orbit descent of relative Picard representations -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits NeronModelInfra Opposite

universe u

namespace AlgebraicGeometry.RelPicard

open SmoothProperCurve GoodReductionJacobian

theorem exists_representsRelSubPic_of_finite_etale_descent_of_bijective_sections_of_forall_orbit
    (R : Type u) [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hH0 : ∀ (A : Type u) [CommRing A] [Algebra R A],
      let : Algebra A
          Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤) :=
            Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd c (Scheme.TwoAffineOpenCover.specMap R A)) ⊤
      Function.Bijective (algebraMap A
        Γ(Limits.pullback c (Scheme.TwoAffineOpenCover.specMap R A), ⊤)))
    (R' : Type u) [CommRing R'] [Algebra R R'] [Module.Finite R R'] [Algebra.Etale R R']
    [Module.FaithfullyFlat R R']
    (D' : RelativePic0Designation R' (SmoothProperCurve.baseChange R c R'))
    (h' : RepresentsRelSubPic (SmoothProperCurve.baseChange R c R')
      (SmoothProperCurve.sectionBaseChange R' ε)
      (algEquivZeroCut (SmoothProperCurve.baseChange R c R')
        (SmoothProperCurve.sectionBaseChange R' ε)) D')
    (hsm : Smooth D'.toBase) (hsep : IsSeparated D'.toBase) (hqc : QuasiCompact D'.toBase)
    (hgc : GeometricallyConnected D'.toBase)
    (haff : ∀ x : D'.P, ∃ W : D'.P.Opens, IsAffineOpen W ∧
      ∀ r : ↑(pullback (D'.toBase ≫ SmoothProperCurve.specMap R R')
        (SmoothProperCurve.specMap R R')),
        (pullback.fst (D'.toBase ≫ SmoothProperCurve.specMap R R')
          (SmoothProperCurve.specMap R R')) r = x →
        (DescentAction.ofRepresentableBy (SmoothProperCurve.specMap R R')
          (relSubPicPresheaf c ε (algEquivZeroCut c ε)) D'.toBase
          (AlgebraicGeometry.RelPicard.BaseChange.representableByRestrict c ε R' h')).act r ∈ W) :
    ∃ D : RelativePic0Designation R c,
      Nonempty (RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) ∧
        Smooth D.toBase ∧ IsSeparated D.toBase ∧ QuasiCompact D.toBase ∧
        GeometricallyConnected D.toBase ∧
        ∃ e : pullback D.toBase (SmoothProperCurve.specMap R R') ≅ D'.P,
          e.hom ≫ D'.toBase = pullback.snd D.toBase (SmoothProperCurve.specMap R R') := by
  have sheaf :=
    isSheafFor_relSubPicPresheaf_algEquivZeroCut_finite_faithfullyFlat_of_bijective_sections
      R c ε hH0 R'
  obtain ⟨D, universal, i, square⟩ := BaseChange.descendPointed c ε R' h' sheaf
    (DescentAction.effective_of_finiteEtale_of_forall_orbit R R' _ haff)
  obtain ⟨sm, sep, qc, gc⟩ :=
    smooth_isSeparated_quasiCompact_geometricallyConnected_of_faithfullyFlat_baseChange
      R R' D.toBase D'.toBase hsm hsep hqc hgc i square
  exact ⟨D, ⟨universal⟩, sm, sep, qc, gc, i, square⟩

end AlgebraicGeometry.RelPicard

end
