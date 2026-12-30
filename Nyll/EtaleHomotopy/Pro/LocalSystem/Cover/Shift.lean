/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Dimension shifting for the first term of a short exact sequence

The two four-lemma arguments are separated because the injectivity
statement in degree `n` for the cokernel will be used to prove
surjectivity in degree `n` for a local system.
-/

@[expose] public section

open CategoryTheory ComposableArrows Abelian HomologicalComplex HomologicalComplex.HomologySequence

namespace EtaleHomotopy.LocalSystem

variable {A : Type*} [Category* A] [Abelian A]
  {S T : ShortComplex (CochainComplex A ℕ)} (φ : S ⟶ T)
  (hS : S.ShortExact) (hT : T.ShortExact)

include hS hT

/-- Injectivity for the first term, using the previous connecting map. -/
theorem mono_left_cohomology (n : ℕ) (m : Mono (homologyMap φ.τ₂ n))
    (prev : ∀ i, i + 1 = n → Epi (homologyMap φ.τ₂ i) ∧ Mono (homologyMap φ.τ₃ i)) :
    Mono (homologyMap φ.τ₁ n) := by
  cases n with
  | zero =>
    have := hS.mono_f
    have := mono_homologyMap_of_mono_of_not_rel S.f 0 (fun i ↦ Nat.succ_ne_zero i)
    have eq := (homologyFunctor A _ 0).congr_map φ.comm₁₂
    dsimp at eq
    simp only [homologyMap_comp] at eq
    exact mono_of_mono_fac eq
  | succ i =>
    exact mono_of_epi_of_mono_of_mono
      ((δ₀Functor ⋙ δlastFunctor).map (mapComposableArrows₅ φ hS hT i (i + 1) rfl))
      (composableArrows₅_exact hS i (i + 1) rfl).δ₀.δlast
      (composableArrows₅_exact hT i (i + 1) rfl).δ₀.δlast
      (prev i rfl).1 (prev i rfl).2 m

/-- Surjectivity for the first term from injectivity on the third term. -/
theorem epi_left_cohomology (n : ℕ) (m : Epi (homologyMap φ.τ₂ n))
    (q : Mono (homologyMap φ.τ₃ n))
    (prev : ∀ i, i + 1 = n → Epi (homologyMap φ.τ₃ i)) :
    Epi (homologyMap φ.τ₁ n) := by
  cases n with
  | zero =>
    have := hT.mono_f
    exact epi_of_mono_of_epi_of_mono (mapComposableArrows₂ φ 0)
      (composableArrows₂_exact hS 0) (composableArrows₂_exact hT 0)
      (mono_homologyMap_of_mono_of_not_rel T.f 0 (fun i ↦ Nat.succ_ne_zero i)) m q
  | succ i =>
    exact epi_of_epi_of_epi_of_mono
      ((δ₀Functor ⋙ δ₀Functor).map (mapComposableArrows₅ φ hS hT i (i + 1) rfl))
      (composableArrows₅_exact hS i (i + 1) rfl).δ₀.δ₀
      (composableArrows₅_exact hT i (i + 1) rfl).δ₀.δ₀
      (prev i rfl) m q

end EtaleHomotopy.LocalSystem
