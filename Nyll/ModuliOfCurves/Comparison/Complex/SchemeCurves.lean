/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ModuliOfCurves.Comparison.Complex.AffineCurvePaths
public import Nyll.ModuliOfCurves.Comparison.Properness
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Properties

/-!
# From characters to the strong topology on complex points
-/

@[expose] public noncomputable section

namespace Nyll.ModuliOfCurves.Comparison

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Point

variable {X : Scheme.{0}} [IsAffine X] (r : X ⟶ Spec (.of ℂ))

/-- An affine integral complex curve, viewed as a scheme, has path connected
complex points in the strong topology. Singular points are allowed. -/
theorem joined_of_dimension_one [IsIntegral X] [LocallyOfFiniteType r]
    (hd : topologicalKrullDim X = 1) (x y : Point r) : Joined x y := by
  let e := Scheme.ΓSpecIso (.of ℂ)
  let : Algebra ℂ Γ(X, ⊤) := (e.inv ≫ r.appTop).hom.toAlgebra
  have hft : r.appTop.hom.FiniteType :=
    HasRingHomProperty.appTop (P := @LocallyOfFiniteType) r inferInstance
  have : Algebra.FiniteType ℂ Γ(X, ⊤) :=
    hft.comp (RingHom.FiniteType.of_surjective e.inv.hom
      (ConcreteCategory.bijective_of_isIso e.inv).surjective)
  have hdim : ringKrullDim Γ(X, ⊤) = 1 := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
    exact (IsHomeomorph.topologicalKrullDim_eq _
      X.isoSpec.hom.homeomorph.isHomeomorph).symm.trans hd
  have ce (z : Point r) (c : ℂ) : z.eval (algebraMap ℂ Γ(X, ⊤) c) = c := by
    have h : (e.inv ≫ r.appTop) ≫ z.val.appTop ≫ e.hom = 𝟙 _ := by
      rw [Category.assoc, ← Category.assoc r.appTop, ← Scheme.Hom.comp_appTop, z.over,
        Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]
    exact ConcreteCategory.congr_hom h c
  let P (z : Point r) : ComplexPoint Γ(X, ⊤) :=
    ⟨{ toRingHom := z.eval, commutes' := ce z }⟩
  have he (w : ComplexPoint Γ(X, ⊤)) :
      ∃ z : Point r, ∀ a, z.eval a = w.eval a := by
    obtain ⟨z, hz⟩ := exists_hom w.eval.toRingHom
    have ho : z ≫ r = 𝟙 _ := by
      apply ext_of_isAffine
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop, ← cancel_epi e.inv,
        ← cancel_mono e.hom, Category.assoc, Category.assoc, hz, Category.comp_id, Iso.inv_hom_id]
      exact ConcreteCategory.hom_ext _ _ fun c => w.eval.commutes c
    exact ⟨⟨z, ho⟩, fun a => ConcreteCategory.congr_hom hz a⟩
  choose F hF using he
  have hc : Continuous F := by
    rw [continuous_iff]
    intro a
    simp only [hF]
    exact ComplexPoint.continuous_eval a
  have hl (z : Point r) : F (P z) = z := eval_ext (hF _)
  have H := (ComplexPoint.joined_curve hdim (P x) (P y)).map hc
  rwa [hl, hl] at H

end Point

end Nyll.ModuliOfCurves.Comparison
