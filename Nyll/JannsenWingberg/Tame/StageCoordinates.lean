/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Tame.SplitTameStages

/-! # Coordinates of the marked words in a finite tame stage -/

public section

namespace JannsenWingberg.TamePresentation

/-- The stage is the concrete semidirect product with its prescribed periods.
Its marked word τⁱσʲ has coordinates `(i mod e, j mod f)` under the same isomorphism. -/
theorem exists_stageEquiv_finiteTameGroup {q M : ℕ} (hq : 1 < q) (hM : 0 < M) (m : ℕ) :
    let e := inertiaPeriod q M m
    let f := frobeniusPeriod M m
    ∃ (hf : 0 < f) (h : (q : ZMod e) ^ f = 1) (E : Stage q M m ≃* FiniteTameGroup hf h),
      ∀ i j : ℕ, E (stageProjection q M m (tau q) ^ i * stageProjection q M m (sigma q) ^ j) =
        ⟨Multiplicative.ofAdd (i : ZMod e), Multiplicative.ofAdd (j : ZMod f)⟩ := by
  obtain ⟨hf, h, E, hσ, hτ⟩ := exists_stage_marked_mulEquiv_split hq hM m
  refine ⟨hf, h, E, ?_⟩
  intro i j
  rw [map_mul, map_pow, map_pow, hτ, hσ]
  exact finiteTameTau_pow_mul_sigma_pow hf h i j

end JannsenWingberg.TamePresentation
