/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Tactic.Abel

/-! # A marked functional on the same orthogonal complement -/

public section

namespace ProCGroups.FiniteAlgebra

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- A linear functional vanishing on the marked plane evaluates only the
remaining component of the same displayed sum. -/
theorem linearMap_markedPlane_sum
    (B : V →ₗ[R] R) (ν w : V) (hν : B ν = 0) (hw : B w = 0)
    (u v : R) (x : V) : B (u • ν + v • w + x) = B x := by
  rw [B.map_add, B.map_add, map_smul, map_smul, hν, hw,
    smul_zero, smul_zero, zero_add, zero_add]

/-- A nonzero functional vanishing on the marked plane remains nonzero on
the same explicitly specified orthogonal complement. -/
theorem linearMap_orthogonalComplement_ne_zero
    (b : V →ₗ[R] V →ₗ[R] R) (ν w : V)
    (halt : ∀ x, b x x = 0) (hOne : b w ν = 1)
    (S : Submodule R V) (hS : S = (b w).ker ⊓ (b.flip ν).ker)
    (B : V →ₗ[R] R) (hν : B ν = 0) (hw : B w = 0) (hB : B ≠ 0) :
    B.comp S.subtype ≠ 0 := by
  intro hn
  apply hB
  apply LinearMap.ext
  intro x
  let y := x - b w x • ν - b x ν • w
  have hy : y ∈ S := by
    rw [hS]
    constructor
    · change b w (x - b w x • ν - b x ν • w) = 0
      rw [map_sub, map_sub, map_smul, map_smul, hOne, halt w,
        smul_eq_mul, smul_eq_mul, mul_one, mul_zero, sub_self, sub_zero]
    · change b.flip ν (x - b w x • ν - b x ν • w) = 0
      rw [map_sub, map_sub, map_smul, map_smul]
      change b x ν - b w x • b ν ν - b x ν • b w ν = 0
      rw [halt ν, hOne, smul_eq_mul, smul_eq_mul, mul_zero, mul_one, sub_zero, sub_self]
  have hxy : b w x • ν + b x ν • w + y = x := by dsimp only [y]; abel
  have hyZero : B y = 0 := congrArg (fun f : S →ₗ[R] R => f ⟨y, hy⟩) hn
  change B x = 0
  exact (congrArg B hxy).symm.trans
    ((linearMap_markedPlane_sum B ν w hν hw (b w x) (b x ν) y).trans hyZero)

end ProCGroups.FiniteAlgebra
