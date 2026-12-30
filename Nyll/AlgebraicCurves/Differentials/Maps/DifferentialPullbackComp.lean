/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Differentials.Maps.Maps

import StacksFrontier.RingTheory.Kaehler.Basic

/-! # Composition of pullbacks of differentials -/

public section

open AlgebraicCurve KaehlerDifferential

/-- The pullback along a composite is the composite of the pullbacks. -/
theorem AlgebraicCurve.Differential.pullbackAlong_comp
    {K F F' F'' : Type*} [Field K] [Field F] [Field F'] [Field F''] [Algebra K F] [Algebra K F']
    [Algebra K F'']
    (φ : F →ₐ[K] F') (ψ : F' →ₐ[K] F'') (ω : Ω[F⁄K]) :
    AlgebraicCurve.Differential.pullbackAlong (ψ.comp φ) ω =
      AlgebraicCurve.Differential.pullbackAlong ψ
        (AlgebraicCurve.Differential.pullbackAlong φ ω) := by
  let _ : Algebra F F' := algebraAlong φ
  let _ : Algebra F' F'' := algebraAlong ψ
  let _ : Algebra F F'' := algebraAlong (ψ.comp φ)
  have := isScalarTower_along φ
  have := isScalarTower_along ψ
  have := isScalarTower_along (ψ.comp φ)
  have : IsScalarTower F F' F'' := IsScalarTower.of_algebraMap_eq' rfl
  exact (LinearMap.congr_fun (KaehlerDifferential.map_comp_map K F F' F'') ω).symm
