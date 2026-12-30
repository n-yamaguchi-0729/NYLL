/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.IdealProductDivisor
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.RelativeDivisorEulerCharTensorLineBundleEq
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOfH0
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.IEqZeroSchemeIdealNeZero
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIsoInvModuleZeroSchemeIdeal
public import Nyll.AlgebraicCurves.RelativeDivisors.LineBundles.InvertibleI
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal

/-! # Clearing the negative part of a line bundle by a large effective divisor -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry

theorem Scheme.TwoAffineOpenCover.sectionOfPositiveRank {k : Type u} [Field k] {Y : Scheme.{u}}
    (V : Y.TwoAffineOpenCover) (y : Y ⟶ Spec (.of k)) (M : Y.Modules)
    (pos : 0 < Module.finrank k (V.sectionsOf y M).H0) : ∃ s : 𝟙_ Y.Modules ⟶ M, s ≠ 0 := by
  obtain ⟨e, _⟩ := V.exists_linearEquiv_sectionsOf_H0 y M
  let a := (Scheme.Modules.unitHomEquivTop M).symm.trans e.toEquiv
  have := Module.nontrivial_of_finrank_pos pos
  obtain ⟨z, hz⟩ := exists_ne (a 0)
  exact ⟨a.symm z, fun eq => hz ((a.apply_symm_apply z).symm.trans (congrArg a eq))⟩

namespace RelEffCartierDiv

theorem degreeAbove {C S T : Scheme.{u}} {f : C ⟶ S} [IsSeparated f]
    [SmoothOfRelativeDimension 1 f] {t : T ⟶ S} {d : ℕ}
    (D : RelEffCartierDiv f d t) (hd : 0 < d) (n : ℕ) :
    ∃ r, n < r ∧ Nonempty (RelEffCartierDiv f r t) := by
  induction n with
  | zero => exact ⟨d, hd, ⟨D⟩⟩
  | succ n ih =>
    obtain ⟨r, hr, ⟨E⟩⟩ := ih
    obtain ⟨F, _⟩ := exists_I_eq_mul D E
    exact ⟨d + r, by omega, ⟨F⟩⟩

theorem exists_nonempty_tensor_lineBundle_iso_lineBundle
    {𝒞 S : Scheme.{u}} {f : 𝒞 ⟶ S} [IsProper f] [SmoothOfRelativeDimension 1 f]
      [GeometricallyIrreducible f]
    {k : Type u} [Field k] (x : Spec (CommRingCat.of k) ⟶ S)
    (𝒱 : (pullback f x).TwoAffineOpenCover)
    {r₀ : ℕ} (E₀ : RelEffCartierDiv f r₀ x) (hr₀ : 0 < r₀)
    (M : (pullback f x).Modules) (hM : Scheme.Modules.IsInvertible M) :
    ∃ (r₁ r₂ : ℕ) (E₁ : RelEffCartierDiv f r₁ x) (E₂ : RelEffCartierDiv f r₂ x),
      Nonempty (M ⊗ E₂.lineBundle ≅ E₁.lineBundle) := by
  obtain ⟨d, bound, ⟨D⟩⟩ := E₀.degreeAbove hr₀
    (Module.finrank k (𝒱.sectionsOf (pullback.snd f x) M).H1)
  have line := hM.tensor D.isInvertible_I.isInvertible_invModule
  obtain ⟨s, hs⟩ := 𝒱.sectionOfPositiveRank (pullback.snd f x) (M ⊗ D.lineBundle) (by
    have balance := eulerChar_tensor_lineBundle_eq x D M hM 𝒱
    omega)
  obtain ⟨r, E, eq⟩ := exists_I_eq_zeroSchemeIdeal_of_ne_zero_of_isProper x line s hs
  refine ⟨r, d, E, D, ?_⟩
  change Nonempty (M ⊗ D.lineBundle ≅ E.I.invModule)
  have inv := E.isInvertible_I
  rw [eq] at inv ⊢
  obtain ⟨iso, _⟩ := line.exists_iso_invModule_zeroSchemeIdeal s inv
  exact ⟨iso⟩

end RelEffCartierDiv

end AlgebraicGeometry
