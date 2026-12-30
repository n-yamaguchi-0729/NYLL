module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Differentials.Basic

/-!
# Scalar law for transport of differentials
-/

public section

open AlgebraicCurve in
theorem _root_.AlgebraicCurve.pullbackDiff_smul {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F] [Algebra K F'] (φ : F →ₐ[K] F') (g : F) (ω : Ω[F⁄K]) :
    pullbackDiff φ (g • ω) = φ g • pullbackDiff φ ω :=
  (differentialTransport φ).property.2 g ω
