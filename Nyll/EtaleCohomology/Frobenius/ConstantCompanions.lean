/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.DeligneConjectureConclusions

/-!
# Deligne's hypotheses for the constant representation

Over the prime field the common characteristic polynomial is `(X - 1)^r`.
Every finite place admits the constant representation as a companion.
-/

public section

open Polynomial Matrix Stacks.EtaleCohomology

namespace EtaleCohomology

private theorem trivial_charpoly {G K : Type*} [Group G] [Field K] (r : ℕ) (g : G) :
    (((1 : G →* GL (Fin r) K) g : GL (Fin r) K) : Matrix (Fin r) (Fin r) K).charpoly =
      (X - 1) ^ r := by
  change (1 : Matrix (Fin r) (Fin r) K).charpoly = _
  rw [Matrix.charpoly_one, Fintype.card_fin]

/-- The three coefficient, purity and companion conditions in Tag 03VH
hold for the trivial action, including the rank-one constant sheaf. -/
theorem hasDeligneConclusions_trivial {G P K : Type*} [Group G] [TopologicalSpace G]
    [Field K] [CharZero K] (Fr : P → G) (p r : ℕ) (ι : K →+* ℂ) :
    HasDeligneConclusions Fr p ι (1 : G →* GL (Fin r) K) := by
  let E : IntermediateField ℚ K := ⊥
  have : FiniteDimensional ℚ E := by unfold E; infer_instance
  let : NumberField E := {}
  let Q : E[X] := (X - 1) ^ r
  have hQ (x : P) : Q.map (algebraMap E K) =
      (((1 : G →* GL (Fin r) K) (Fr x) : GL (Fin r) K) : Matrix (Fin r) (Fin r) K).charpoly := by
    rw [trivial_charpoly]
    simp only [Q, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
  refine ⟨⟨E, inferInstance, ?_⟩, ?_, ⟨E, inferInstance, fun _ => Q, hQ, ?_⟩⟩
  · intro x n
    rw [← hQ x, coeff_map]
    exact (Q.coeff n).property
  · intro x z hz
    rw [trivial_charpoly, IsRoot] at hz
    have he : (z - 1) ^ r = 0 := by simpa using hz
    rw [sub_eq_zero.mp (eq_zero_of_pow_eq_zero he), norm_one]
  · intro v _
    refine ⟨1, continuous_const, fun x => ?_⟩
    rw [trivial_charpoly]
    simp only [Q, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]

end EtaleCohomology
