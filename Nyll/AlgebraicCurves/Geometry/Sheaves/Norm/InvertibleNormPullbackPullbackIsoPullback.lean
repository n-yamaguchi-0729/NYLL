/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Norm.NormPullbackIsoTensorPow
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowerComparison

/-! # The norm of a line descending to a further base -/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Scheme.Modules

theorem norm_of_presented_pullback
    {X Y T : Scheme.{u}} (π : X ⟶ Y) [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
    (d : ℕ) (hd : ∀ y : Y, π.finrank y = d) (q : Y ⟶ T)
    {M : T.Modules} {L : Y.Modules} (line : IsInvertible L) (model : L ≅ (pullback q).obj M) :
    Nonempty (normModule π d ((pullback π).obj L) ≅ (pullback q).obj (M.tensorPow d)) :=
  (nonempty_normModule_pullback_iso_tensorPow π d hd line).map fun comparison =>
    comparison ≪≫ tensorPowMapIso model d ≪≫ (pullbackTensorPowIso q M d).symm

theorem exists_isInvertible_normModule_pullback_pullback_iso_pullback
    {X Y T : Scheme.{u}} (π : X ⟶ Y) [IsFinite π] [Flat π] [LocallyOfFinitePresentation π]
    (d : ℕ) (hd : ∀ y : Y, π.finrank y = d) (q : Y ⟶ T)
    {M : T.Modules} (hM : IsInvertible M) :
    ∃ N : T.Modules, IsInvertible N ∧
      Nonempty (normModule π d ((pullback π).obj ((pullback q).obj M)) ≅ (pullback q).obj N) :=
  ⟨M.tensorPow d, hM.tensorPow d,
    norm_of_presented_pullback π d hd q (hM.pullback q) (Iso.refl _)⟩

end AlgebraicGeometry.Scheme.Modules
