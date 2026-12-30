/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalenceIffEulerCharSectionsOfEq
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Vanishing.ModulesInvertibleNontrivialH0SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgebraicEquivalenceIsoTensorUnit
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOfH0
public import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.IrreducibleSeparablyClosed

/-! # Triviality of degree-zero line bundles in genus zero -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.RelPicard

namespace AlgebraicGeometry.RelPicard.IsAlgEquivZero

/-- In genus zero algebraically trivial bundles have a nonzero section, hence are trivial. -/
theorem trivialOfGenusZero {k : Type u} [Field k] [IsAlgClosed k] {Y : Scheme.{u}}
    (y : Y ⟶ Spec (.of k)) [IsIntegral Y] [IsProper y] [SmoothOfRelativeDimension 1 y]
    (V : Y.TwoAffineOpenCover)
    (genus : Module.finrank k (V.sectionsOf y (𝟙_ Y.Modules)).H1 = 0)
    {M : Y.Modules} (line : Scheme.Modules.IsInvertible M) (h : IsAlgEquivZero y M) :
    Nonempty (M ≅ 𝟙_ Y.Modules) := by
  have : Nontrivial (V.sectionsOf y M).H0 :=
    Scheme.Modules.IsInvertible.nontrivial_H0_sectionsOf_of_le_eulerChar_sub k y M line V (by
      erw [(isAlgEquivZero_iff_eulerChar_sectionsOf_eq k y M line V).mp h, sub_self]
      have hcast := congrArg (Nat.cast : ℕ → ℤ) genus
      rw [Nat.cast_zero] at hcast
      exact hcast.le)
  obtain ⟨e, _⟩ := V.exists_linearEquiv_sectionsOf_H0 y M
  have : Nontrivial (𝟙_ Y.Modules ⟶ M) :=
    ((Scheme.Modules.unitHomEquivTop M).symm.trans e.toEquiv).nontrivial
  obtain ⟨s, hs⟩ := exists_ne (0 : 𝟙_ Y.Modules ⟶ M)
  have : GeometricallyIrreducible y :=
    geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k _ y
  exact nonempty_iso_tensorUnit_of_ne_zero y V line h s hs

theorem nonempty_pullback_iso_tensorUnit_of_finrank_H1_eq_zero
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k))
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) (h0 : IsAlgEquivZero x L)
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of k))
    [IsIntegral Y] [IsProper y] [SmoothOfRelativeDimension 1 y]
    (𝒲 : Y.TwoAffineOpenCover)
    (h10 : Module.finrank k
      (𝒲.sectionsOf y (SheafOfModules.unit Y.ringCatSheaf : Y.Modules)).H1 = 0)
    (i : Y ⟶ X) (hi : i ≫ x = y) :
    Nonempty ((Scheme.Modules.pullback i).obj L ≅ 𝟙_ Y.Modules) :=
  trivialOfGenusZero y 𝒲 h10 (hL.pullback i) (h0.pullback i hi)

end AlgebraicGeometry.RelPicard.IsAlgEquivZero
