/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! # Identifying the orthogonal line of a codimension-one subspace -/

public section

namespace LinearMap.BilinForm

variable {k H : Type*} [Field k] [AddCommGroup H] [Module k H] [FiniteDimensional k H]

/-- A subspace annihilating the hyperplane perpendicular to a nonzero vector is its
span if the quotient of the hyperplane has codimension two in the ambient space. -/
theorem eq_span_singleton_of_cutoff
    (b : H ≃ₗ[k] Module.Dual k H) (ha : b.toLinearMap.IsAlt) (ν : H) (hν : ν ≠ 0)
    (P C : Submodule k H) (hP : P = (b.toLinearMap.flip ν).ker)
    (hAnn : ∀ (x : C) (y : P), b x y = 0) {d : ℕ}
    (hH : Module.finrank k H = d + 2)
    (hQ : Module.finrank k (P ⧸ C.comap P.subtype) = d) :
    C = k ∙ ν := by
  let B : LinearMap.BilinForm k H := b.toLinearMap
  have hLeft : B.SeparatingLeft := by
    intro x hx
    apply b.injective
    ext y
    exact (hx y).trans (by rw [map_zero, LinearMap.zero_apply])
  have hB : B.Nondegenerate :=
    ⟨hLeft, fun x hx => hLeft x fun y => ha.isRefl y x (hx y)⟩
  have hPorth : B.orthogonal (k ∙ ν) = P := by
    rw [orthogonal_span_singleton_eq_toLin_ker, hP]
    ext x
    change B ν x = 0 ↔ B x ν = 0
    exact ⟨ha.isRefl ν x, ha.isRefl x ν⟩
  have hCorth : C ≤ B.orthogonal P :=
    fun x hx y hy => ha.isRefl x y (hAnn ⟨x, hx⟩ ⟨y, hy⟩)
  have hCP : C ≤ P := by
    have hνP : ν ∈ P := by
      rw [hP]
      exact ha ν
    intro x hx
    rw [hP]
    exact hAnn ⟨x, hx⟩ ⟨ν, hνP⟩
  have hC : C ≤ k ∙ ν := by
    rwa [← hPorth, B.orthogonal_orthogonal hB ha.isRefl] at hCorth
  have hdimP : Module.finrank k P = d + 1 := by
    rw [← hPorth, B.finrank_orthogonal hB, finrank_span_singleton hν, hH]
    omega
  have hdimC := Submodule.finrank_quotient_add_finrank (C.comap P.subtype)
  rw [hQ, (Submodule.comapSubtypeEquivOfLe hCP).finrank_eq, hdimP] at hdimC
  apply Submodule.eq_of_le_of_finrank_eq hC
  rw [finrank_span_singleton hν]
  omega

end LinearMap.BilinForm
