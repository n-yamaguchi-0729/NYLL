module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Bases.FlagAdaptedBasisAtLSpaceNsmulPoleDivisorSucc

/-!
# Exists flag Adapted Basis At l Space nsmul pole Divisor
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Cohomology.RiemannRoch.Proofs.FlagAdaptedPoleBasis

open AlgebraicCurve

theorem _root_.AlgebraicCurve.exists_flagAdaptedBasisAt_lSpace_nsmul_poleDivisor
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (x : F) (hx : Transcendental K x)
    (D : Divisor K F) (hD : ∀ v : Place K F, D v = max 0 (-v.ord x))
    (hFD : ∀ M : ℕ, FiniteDimensional K ↥(LSpace (M • D)))
    (hell0 : ell (0 : Divisor K F) = 1) (M₁ : ℕ) :
    ∃ (d' : ℕ) (y : Fin d' → F) (e : Fin d' → ℕ),
      (∀ σ, e σ ≤ M₁) ∧
      (∀ σ, y σ ∈ LSpace ((e σ) • D)) ∧
      (∀ M ≤ M₁, (LSpace (M • D) : Submodule K F)
        ≤ Submodule.span K {z | ∃ σ j, j + e σ ≤ M ∧ z = x ^ j * y σ}) ∧
      (∀ M ≤ M₁, LinearIndependent K
        (fun p : {p : Fin d' × ℕ // p.2 + e p.1 ≤ M} => x ^ p.val.2 * y p.val.1)) := by
  have hun : (1 : F) ∈ LSpace (0 : Divisor K F) := one_mem_lSpace_zero
  have hdim : Module.finrank K (LSpace (0 : Divisor K F)) = 1 := hell0
  let : FiniteDimensional K (LSpace (0 : Divisor K F)) :=
    ((zero_smul ℕ D) ▸ hFD 0)
  have hspace : LSpace (0 : Divisor K F) = Submodule.span K {(1 : F)} := by
    symm
    apply Submodule.eq_of_le_of_finrank_le
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hun))
    exact le_of_eq (hdim.trans (finrank_span_singleton (one_ne_zero : (1 : F) ≠ 0)).symm)
  have hbaseLI : LinearIndependent K (fun _ : Fin 1 => (1 : F)) :=
    linearIndependent_unique_iff.mpr one_ne_zero
  induction M₁ with
  | zero =>
    refine ⟨1, fun _ => 1, fun _ => 0, fun _ => le_rfl, ?_, ?_, ?_⟩
    · simpa only [zero_smul] using fun _ : Fin 1 => hun
    · intro m hm
      obtain rfl := Nat.eq_zero_of_le_zero hm
      rw [zero_smul, hspace]
      exact Submodule.span_mono (Set.singleton_subset_iff.mpr
        ⟨0, 0, le_rfl, by simp only [pow_zero, mul_one]⟩)
    · intro m hm
      obtain rfl := Nat.eq_zero_of_le_zero hm
      have hinj : Function.Injective (fun p : {p : Fin 1 × ℕ // p.2 + 0 ≤ 0} => p.val.1) := by
        intro p q hpq
        apply Subtype.ext
        exact Prod.ext hpq ((Nat.eq_zero_of_le_zero p.property).trans
          (Nat.eq_zero_of_le_zero q.property).symm)
      convert hbaseLI.comp _ hinj using 1
      ext p
      have hp : p.val.2 = 0 := Nat.eq_zero_of_le_zero (by simpa only [add_zero] using p.property)
      rw [hp, pow_zero, mul_one]
      rfl
  | succ m ih =>
    obtain ⟨d', y, e, he, hy, hspan, hind⟩ := ih
    exact exists_flagAdaptedBasisAt_lSpace_nsmul_poleDivisor_succ
      x hx D hD hFD hell0 m y e he hy hspan hind
end AlgebraicCurves.Cohomology.RiemannRoch.Proofs.FlagAdaptedPoleBasis
end ProofImplementation
