/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.Ring
public import Mathlib.Data.List.FinRange
public import Mathlib.Algebra.BigOperators.Fin
public import Nyll.AlgebraicCurves.RelativeDivisors.Cartier.Cartier
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.IdealSheafModule
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleInvModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealInvertibleModule
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Divisors.InvertibleIdealPow
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOf
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.InverseIdealPowerEulerCharacteristic
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.IdealPowerEulerCharacteristic

/-! # Signed Euler degrees for a list of ideal twists -/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u v

namespace AlgebraicGeometry


namespace Scheme.IdealSheafData

theorem HasEulerDegree.fold {k : Type u} [Field k] {X Y : Scheme.{u}}
    {ι : Y ⟶ X} {y : Y ⟶ Spec (.of k)} {V : Y.TwoAffineOpenCover}
    {F : Type v} (I : F → X.IdealSheafData) (d : F → ℤ)
    (h : ∀ i, HasEulerDegree ι y V (I i) (d i)) (a b : F → ℕ)
    {N : X.Modules} (hN : Modules.IsInvertible N) (l : List F) :
    let M := l.foldr (fun i P => (I i ^ a i).invModule ⊗ (I i ^ b i).module ⊗ P) N
    Modules.IsInvertible M ∧
      V.eulerNumber y ((Modules.pullback ι).obj M) =
        V.eulerNumber y ((Modules.pullback ι).obj N) +
          (l.map fun i => ((a i : ℤ) - b i) * d i).sum := by
  induction l with
  | nil =>
    simp only [List.foldr_nil, List.map_nil, List.sum_nil, add_zero]
    exact ⟨hN, trivial⟩
  | cons i l ih =>
    have pos := (h i).pow (a i)
    have neg := (h i).pow (b i)
    have mid := neg.invertible.isInvertible_module.tensor ih.1
    refine ⟨pos.invertible.isInvertible_invModule.tensor mid, ?_⟩
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [pos.twist mid, neg.untwist ih.1, ih.2, sub_mul]
    ring

end Scheme.IdealSheafData

namespace Scheme.IdealSheafData.IsInvertible

theorem eulerChar_sectionsOf_pullback_foldr_pow_invModule_tensor_pow_module_tensor_eq_add_sum
    {k : Type u} [Field k] {X Y : Scheme.{u}} (ι : Y ⟶ X) (y : Y ⟶ Spec (CommRingCat.of k))
      [IsProper y]
    {m : ℕ} (I : Fin m → X.IdealSheafData) (hI : ∀ j, (I j).IsInvertible) (hIY : ∀ j, ((I j).comap
      ι).IsInvertible)
    (d : Fin m → ℕ) (hZ : ∀ j, IsFinite (((I j).comap ι).subschemeι ≫ y))
    (hdeg : ∀ j (t : Spec (CommRingCat.of k)), (((I j).comap ι).subschemeι ≫ y).finrank t = d j)
    (pos neg : Fin m → ℕ) (N : X.Modules) (hN : Scheme.Modules.IsInvertible N) (𝒲 :
      Y.TwoAffineOpenCover) :
    (Module.finrank k (𝒲.sectionsOf y ((Scheme.Modules.pullback ι).obj
        ((List.finRange m).foldr (fun j M => ((I j) ^ (pos j)).invModule ⊗ ((I j) ^ (neg j)).module
          ⊗ M) N))).H0 : ℤ)
        - Module.finrank k (𝒲.sectionsOf y ((Scheme.Modules.pullback ι).obj
        ((List.finRange m).foldr (fun j M => ((I j) ^ (pos j)).invModule ⊗ ((I j) ^ (neg j)).module
          ⊗ M) N))).H1
      = (Module.finrank k (𝒲.sectionsOf y ((Scheme.Modules.pullback ι).obj N)).H0 : ℤ)
        - Module.finrank k (𝒲.sectionsOf y ((Scheme.Modules.pullback ι).obj N)).H1
        + ∑ j, ((pos j : ℤ) - (neg j : ℤ)) * (d j : ℤ) := by
  have result := Scheme.IdealSheafData.HasEulerDegree.fold I (fun i => (d i : ℤ))
    (fun i => (hI i).hasEulerDegree ι y 𝒲 (hIY i) (hZ i) (hdeg i)) pos neg hN (List.finRange m)
  have formula := result.2
  rw [← List.ofFn_eq_map, List.sum_ofFn] at formula
  exact formula

end Scheme.IdealSheafData.IsInvertible

end AlgebraicGeometry
