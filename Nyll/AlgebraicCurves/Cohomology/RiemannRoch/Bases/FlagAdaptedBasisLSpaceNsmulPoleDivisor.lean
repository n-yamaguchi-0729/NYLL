module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Bases.FlagAdaptedBasisAtLSpaceNsmulPoleDivisor
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Spaces.LSpaceNsmulSuccPoleDivisorLeSupMapMulLeft
public import Nyll.AlgebraicCurves.FunctionFields.LinearAlgebra.LinearIndependentPowMulFlagAdaptedBasisAt

/-!
# Exists flag Adapted Basis l Space nsmul pole Divisor
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Cohomology.RiemannRoch.Proofs.ExistsFlagAdaptedBasisLSpace

open AlgebraicCurve

theorem _root_.AlgebraicCurve.exists_flagAdaptedBasis_lSpace_nsmul_poleDivisor
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    (D : Divisor K F) (hD : ∀ v : Place K F, D v = max 0 (-v.ord x))
    (hFD : ∀ M : ℕ, FiniteDimensional K ↥(LSpace (M • D)))
    (hell0 : ell (0 : Divisor K F) = 1)
    (M₀ d g₀ : ℕ) (_hd : 1 ≤ d)
    (hell : ∀ N, M₀ ≤ N → (ell (N • D) : ℤ) = N * d + 1 - g₀) :
    ∃ (d' : ℕ) (y : Fin d' → F) (e : Fin d' → ℕ),
      (∀ M : ℕ, (LSpace (M • D) : Submodule K F)
        ≤ Submodule.span K {z | ∃ σ j, j + e σ ≤ M ∧ z = x ^ j * y σ}) ∧
      LinearIndependent K (fun p : Fin d' × ℕ => x ^ p.2 * y p.1) ∧
      (∀ σ, y σ ∈ LSpace ((e σ) • D)) := by
  obtain ⟨d', y, e, hle, hy, hspanFin, hLIat⟩ :=
    exists_flagAdaptedBasisAt_lSpace_nsmul_poleDivisor x hx D hD hFD hell0 (M₀ + 1)
  let G (t : ℕ) : Set F := {z | ∃ σ j, j + e σ ≤ t ∧ z = x ^ j * y σ}
  let μ := LinearMap.mulLeft K x
  have hlarge : ∀ m : ℕ, M₀ + 1 ≤ m →
      (LSpace (m • D) : Submodule K F) ≤ Submodule.span K (G m) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact hspanFin _ le_rfl
    | succ m hm ih =>
      have hstep := lSpace_nsmul_succ_poleDivisor_le_sup_map_mulLeft_of_ell_eq
        x D hD hFD M₀ d g₀ hell m hm
      refine hstep.trans (sup_le (ih.trans (Submodule.span_mono ?_)) ?_)
      · rintro _ ⟨σ, j, hj, rfl⟩
        exact ⟨σ, j, hj.trans (Nat.le_succ m), rfl⟩
      · calc
          (LSpace (m • D)).map μ ≤ (Submodule.span K (G m)).map μ := Submodule.map_mono ih
          _ = Submodule.span K (μ '' G m) := Submodule.map_span _ _
          _ ≤ Submodule.span K (G (m + 1)) := by
            apply Submodule.span_mono
            rintro _ ⟨z, ⟨σ, j, hj, rfl⟩, rfl⟩
            refine ⟨σ, j + 1, by omega, ?_⟩
            change x * (x ^ j * y σ) = x ^ (j + 1) * y σ
            rw [pow_succ', mul_assoc]
  have hspanAll (M : ℕ) : (LSpace (M • D) : Submodule K F) ≤ Submodule.span K (G M) :=
    if h : M ≤ M₀ + 1 then hspanFin M h else hlarge M (by omega)
  exact ⟨d', y, e, hspanAll,
    linearIndependent_pow_mul_of_flagAdaptedBasisAt_of_ell_eq
      x D hD hFD M₀ d g₀ hell y e hle hy hspanAll hLIat,
    hy⟩
end AlgebraicCurves.Cohomology.RiemannRoch.Proofs.ExistsFlagAdaptedBasisLSpace
end ProofImplementation
