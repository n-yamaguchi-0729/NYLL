/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Spec
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.FiniteType
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.Representation
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.PolarisationRosati
public import Nyll.AlgebraicCurves.Geometry.AbelianSchemes.Theorems.RelativeGroupLawFgSubalgebraAbelianSchemePropertyBundlePullback
public import Nyll.SchemeTheory.Descent.FgSubalgebraPullbackFinitePresentation
public import Nyll.AbelianVarieties.Geometry.RelativeGroupLawPullbackCompEqMulEq
public import Nyll.JacobianVarieties.Picard.Rigidification.RigidifiedBundleNoetherianDescentAffineOpensPullback

/-! # Noetherian descent on affine opens for rigidified bundles -/

public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra GoodReductionJacobian
open AlgebraicGeometry AlgebraicGeometry.Polarisation

namespace AlgebraicGeometry.RelPicard.RigidifiedLineBundle

/-- Approximate the affine chart over the coefficient ring already carrying the group. -/
theorem exists_noetherian_descent_affineOpens
    {R : Type} [CommRing R] {A : Scheme.{0}} {f : A ⟶ Spec (CommRingCat.of R)}
    (L : RelativeGroupLaw R f) (hA : AbelianSchemePropertyBundle R f)
    {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of R)) [LocallyOfFinitePresentation g]
    (M : RigidifiedLineBundle f (L.one (𝟙 (Spec (CommRingCat.of R)))) g) (U : X.affineOpens) :
    ∃ (R₀ : Type) (_ : CommRing R₀) (_ : IsNoetherianRing R₀) (φ : R₀ →+* R)
        (A₀ : Scheme.{0}) (f₀ : A₀ ⟶ Spec (CommRingCat.of R₀)) (L₀ : RelativeGroupLaw R₀ f₀) (_ :
          AbelianSchemePropertyBundle R₀ f₀)
        (X₀ : Scheme.{0}) (g₀ : X₀ ⟶ Spec (CommRingCat.of R₀)) (_ : LocallyOfFiniteType g₀)
        (M₀ : RigidifiedLineBundle f₀ (L₀.one (𝟙 (Spec (CommRingCat.of R₀)))) g₀)
        (a : A ⟶ A₀) (ha : IsPullback a f f₀ (Spec.map (CommRingCat.ofHom φ)))
        (u : ((U : X.Opens) : Scheme.{0}) ⟶ X₀) (hu : IsPullback u ((U : X.Opens).ι ≫ g) g₀
          (Spec.map (CommRingCat.ofHom φ))),
        (∀ (T : Scheme.{0}) (t : T ⟶ Spec (CommRingCat.of R)) (P Q : SchemeHomOver t f),
          (L.mul t P Q).val ≫ a = (L₀.mul (t ≫ Spec.map (CommRingCat.ofHom φ))
            ⟨P.val ≫ a, by rw [Category.assoc, ha.w, ← Category.assoc, P.property]⟩
            ⟨Q.val ≫ a, by rw [Category.assoc, ha.w, ← Category.assoc, Q.property]⟩).val) ∧
        Nonempty ((M.pullbackAlong (⟨(U : X.Opens).ι, rfl⟩ : SchemeHomOver ((U : X.Opens).ι ≫ g)
          g)).L ≅
          (Scheme.Modules.pullback
            (pullback.map f ((U : X.Opens).ι ≫ g) f₀ g₀ a u (Spec.map (CommRingCat.ofHom φ))
              ha.w.symm hu.w.symm)).obj M₀.L) := by
  have : IsAffine ((U : X.Opens) : Scheme.{0}) := U.property
  obtain ⟨B, finiteB, _, G, b, law, a, square, abelian, _, _, respects⟩ :=
    L.exists_fg_subalgebra_abelianSchemePropertyBundle_isPullback_of_isNoetherianRing
      (A₀ := ℤ) hA ∅
  obtain ⟨D, finiteD, _, V, d, v, fp, qc, qs, chart⟩ :=
    exists_fg_subalgebra_isPullback_of_locallyOfFinitePresentation (A₀ := ↥B)
      ((U : X.Opens).ι ≫ g) ∅
  have finite : (D.restrictScalars ℤ).FG := by
    apply (Subalgebra.fg_iff_finiteType _).mpr
    exact Algebra.FiniteType.trans (R := ℤ) (S := ↥B) (A := ↥D)
      ((Subalgebra.fg_iff_finiteType B).mp finiteB)
      ((Subalgebra.fg_iff_finiteType D).mp finiteD)
  obtain ⟨H, q, mul, good, j, cart, _, _, _, compatible, _⟩ :=
    L.exists_isPullback_comp_eq_mul_eq_of_isPullback_of_comp_eq
      (algebraMap ↥B R) (algebraMap ↥D R) (algebraMap ↥B ↥D)
      (IsScalarTower.algebraMap_eq ↥B ↥D R).symm G b law abelian a square
      (fun _ t => respects t)
  have ht : LocallyOfFiniteType d := inferInstance
  exact @exists_noetherian_descent_affineOpens_of_isPullback_of_isPullback R _ A f L X g _ M U
    (D.restrictScalars ℤ) finite H q mul good j cart compatible V d ht qc qs v chart

end AlgebraicGeometry.RelPicard.RigidifiedLineBundle
