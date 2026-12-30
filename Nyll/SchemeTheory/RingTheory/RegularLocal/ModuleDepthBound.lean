/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Localization.LocalAlgebra
public import Mathlib.RingTheory.KrullDimension.Basic
import StacksFrontier.RingTheory.Depth.Dimension

/-! # Bounding local depth by Krull dimension -/

@[expose] public section

theorem Module.localDepth_le_ringKrullDim {R M : Type*} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Nontrivial M] [Module.Finite R M] :
    .some (Module.localDepth R M) ≤ ringKrullDim R := by
  rw [Module.localDepth_eq_depth]
  have hproper : (IsLocalRing.maximalIdeal R) • (⊤ : Submodule R M) ≠ ⊤ :=
    (Submodule.top_ne_ideal_smul_of_le_jacobson_annihilator
      (IsLocalRing.maximalIdeal_le_jacobson _)).symm
  exact (Module.depth_le_supportDim R _ M hproper).trans (Module.supportDim_le_ringKrullDim R M)
