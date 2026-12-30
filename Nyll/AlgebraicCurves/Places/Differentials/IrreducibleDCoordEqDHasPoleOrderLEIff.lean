/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.LogDeRham
import Nyll.AlgebraicCurves.Differentials.Regular.Polar

/-! # The logarithmic pole predicates in the chosen differential coordinate -/

public section

namespace AlgebraicCurve.Place

open KaehlerDifferential

theorem exists_irreducible_dCoord_eq_D_and_hasPoleOrderLE_iff
    {K F : Type*} [Field K] [Field F] [Algebra K F] (v : AlgebraicCurve.Place K F) :
    ∃ π : v.toValuationSubring, Irreducible π ∧
      v.dCoord = KaehlerDifferential.D K F (π : F) ∧
      (∀ (n : ℕ) (ω : Ω[F⁄K]), v.HasPoleOrderLE n ω ↔
        ∃ f : F, (π : F) ^ n * f ∈ v.toValuationSubring ∧ ω = f • v.dCoord) ∧
      (∀ (n : ℕ) (g : F), v.FnPoleOrderLE n g ↔ (π : F) ^ n * g ∈ v.toValuationSubring) ∧
      (∀ (ω : Ω[F⁄K]) (a : K), v.HasLogResidue ω a ↔
        ∃ f : F, ω = f • v.dCoord ∧ v.HasValue ((π : F) * f) a) := by
  let t : v.toValuationSubring := ⟨v.uniformizer, v.uniformizer_mem_toValuationSubring⟩
  have coordinate : v.unifLDR = (t : F) := rfl
  refine ⟨t, v.irreducible_mk_uniformizer, v.dCoord_eq, ?_, ?_, ?_⟩
  · intro n ω
    rw [HasPoleOrderLE, coordinate]
  · intro n g
    rw [FnPoleOrderLE, coordinate]
  · intro ω a
    rw [HasLogResidue, coordinate]

end AlgebraicCurve.Place
