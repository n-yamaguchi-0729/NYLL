/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Tactic.Choose
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionZeroScheme
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertiblePullbackSectionEqZeroIffMemSupport
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleCoeffIdealLeIdealZeroSchemeIdealEq

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.SectionDifferenceIdeal

/-! # Testing equality of line bundle sections on closed points -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

theorem IsInvertible.eq_of_forall_pullbackSection_eq
    {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [IsReduced X]
    {L : X.Modules} (hL : Scheme.Modules.IsInvertible L) (σ₁ σ₂ : 𝟙_ X.Modules ⟶ L)
    (h : ∀ p : Spec (CommRingCat.of k) ⟶ X, p ≫ f = 𝟙 _ →
      Scheme.Modules.pullbackUnitHom p σ₁ = Scheme.Modules.pullbackUnitHom p σ₂) :
    σ₁ = σ₂ := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace f
  let Z := (zeroSchemeIdeal (σ₁ - σ₂)).support
  have closed : closedPoints X ⊆ (Z : Set X) := by
    intro x hx
    have vanishes : pullbackUnitHom (pointOfClosedPoint f x hx) (σ₁ - σ₂) = 0 := by
      rw [pullbackSection_sub, h _ (pointOfClosedPoint_comp f x hx), sub_self]
    have mem := (hL.pullbackSection_eq_zero_iff_mem_support _ _).mp vanishes
    erw [pointOfClosedPoint_apply] at mem
    exact mem
  have all : Z = ⊤ := by
    apply top_unique
    intro x _
    exact Z.isClosed.closure_subset_iff.mpr closed (by rw [closure_closedPoints]; trivial)
  exact sub_eq_zero.mp (hL.eq_zero_of_zeroSchemeIdeal_eq_bot _
    (Scheme.IdealSheafData.support_eq_top_iff.mp all))

end AlgebraicGeometry.Scheme.Modules
