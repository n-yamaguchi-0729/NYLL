/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIsoInvModuleZeroSchemeIdeal

/-! # Triviality of the inverse ideal of a principal product -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.IdealSheafData

theorem nonempty_invModule_prod_pow_iso_tensorUnit_of_prod_pow_eq_zeroSchemeIdeal
    {X : Scheme.{u}} {ι : Type u} [Fintype ι] (C : ι → X.IdealSheafData)
    (hC : ∀ i, (C i).IsInvertible) (mult : ι → ℕ)
    (t : 𝟙_ X.Modules ⟶ 𝟙_ X.Modules)
    (hprod : ∏ i, C i ^ mult i = Scheme.Modules.zeroSchemeIdeal t) :
    Nonempty ((∏ i, C i ^ mult i).invModule ≅ 𝟙_ X.Modules) := by
  have closed : (∏ i, C i ^ mult i) ∈ invertibleSubmonoid X :=
    (invertibleSubmonoid X).prod_mem fun i _ => (hC i).pow (mult i)
  rw [hprod] at closed ⊢
  obtain ⟨trivialization, _⟩ :=
    (Modules.IsInvertible.unit X).exists_iso_invModule_zeroSchemeIdeal t closed
  exact ⟨trivialization.symm⟩

end AlgebraicGeometry.Scheme.IdealSheafData
