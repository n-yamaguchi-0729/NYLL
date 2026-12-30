/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AbelianVarieties.Basic
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import Nyll.AbelianVarieties.LineBundles.AmpleSections
public import Nyll.SchemeTheory.Morphisms.SmoothRelativeDimension
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.OModulePresheafEulerChar
import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.ModulesFiniteBySectionsPolynomialCoeffPosEulerCharTensorPowEq
import Nyll.AbelianVarieties.Geometry.AbelianSchemeGeometricallyIntegral

/-! # Euler polynomials of finite projective presentations over a field -/

public section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules (toOModulePresheaf)

/-- The local dimensions of a nonempty smooth scheme over a field give the index
of the positive coefficient in the Euler polynomial of a finite presentation. -/
theorem AlgebraicGeometry.Scheme.Modules.FiniteBySections.eulerPolynomial_of_smooth
    {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X] {f : X ⟶ Spec (.of k)}
    {M : X.Modules} (finite : M.FiniteBySections f) (line : Scheme.Modules.IsInvertible M)
    (d : ℕ) [SmoothOfRelativeDimension d f] (U : X.OrderedAffineCover) :
    ∃ p : Polynomial ℚ, 0 < p.coeff d ∧ ∀ n : ℕ,
      ((toOModulePresheaf f (M.tensorPow n)).eulerChar U : ℚ) = p.eval (n : ℚ) := by
  refine Scheme.Modules.FiniteBySections.exists_polynomial_coeff_pos_forall_eulerChar_tensorPow_eq
    f d ?_ M line finite U
  rw [TopologicalSpace.topologicalKrullDim_eq_iSup_localKrullDim,
    iSup_congr (SmoothOfRelativeDimension.localKrullDim_eq_over_field f d), iSup_const]

namespace GoodReductionJacobian.AbelianSchemePropertyBundle

/-- Choose a line bundle whose Euler polynomial has positive coefficient in degree g. -/
theorem exists_isInvertible_coeff_pos_forall_eulerChar_tensorPow_eq
    (K : Type u) [Field K] [IsAlgClosed K] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of K))
    (hA : AbelianSchemePropertyBundle K f) (g : ℕ) [SmoothOfRelativeDimension g f]
    (𝒦 : A.OrderedAffineCover) :
    ∃ 𝓛 : A.Modules, Scheme.Modules.IsInvertible 𝓛 ∧ ∃ q : Polynomial ℚ, 0 < q.coeff g ∧
      ∀ m : ℕ, ((toOModulePresheaf f (𝓛.tensorPow m)).eulerChar 𝒦 : ℚ) = q.eval (m : ℚ) := by
  have : IsIntegral A := hA.isIntegral_of_field
  exact (exists_isInvertible_finiteBySections K f hA).imp fun _ h =>
    ⟨h.1, h.2.eulerPolynomial_of_smooth h.1 g 𝒦⟩

end GoodReductionJacobian.AbelianSchemePropertyBundle
