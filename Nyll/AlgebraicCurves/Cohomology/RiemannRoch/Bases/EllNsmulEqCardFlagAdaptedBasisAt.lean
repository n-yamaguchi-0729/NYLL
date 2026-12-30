/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Mathlib.Logic.Equiv.Prod

import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Bases.MulMemLSpaceNsmulSuccReflects

/-!
# Ell nsmul eq card of flag Adapted Basis At
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Cohomology.RiemannRoch.Proofs.Ell_nsmul_eq_card_of_flagAdaptedBasisAt

open AlgebraicCurve

namespace PDAux2Fae

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem ord_pow (v : Place K F) {x : F} (hx : x ≠ 0) (j : ℕ) :
    v.ord (x ^ j) = j * v.ord x := by
  simpa only [Units.val_mk0, zpow_natCast] using v.ord_zpow (Units.mk0 x hx : Fˣ).val (j : ℤ)

theorem pow_mul_mem_lSpace_nsmul (x : F) (D : Divisor K F)
    (hD : ∀ v : Place K F, D v = max 0 (-v.ord x))
    {y : F} {k : ℕ} (hy : y ∈ LSpace (k • D)) (j : ℕ) :
    x ^ j * y ∈ LSpace ((j + k) • D) := by
  induction j with
  | zero => simpa only [pow_zero, one_mul, zero_add] using hy
  | succ j ih =>
    rw [pow_succ', mul_assoc, Nat.succ_add]
    exact (mul_mem_lSpace_nsmul_succ_and_reflects_of_poleDivisor x D hD (j + k)).1 _ ih

noncomputable scoped instance fintypeIdxFiber {d' : ℕ} (e : Fin d' → ℕ) (m : ℕ) (σ : Fin d') :
    Fintype {j : ℕ // j + e σ ≤ m} :=
  let bound : {j : ℕ // j + e σ ≤ m} → Fin (m + 1) :=
    fun j => ⟨j, by have := j.property; omega⟩
  haveI : Finite {j : ℕ // j + e σ ≤ m} :=
    Finite.of_injective bound (fun a b h => Subtype.ext (congrArg Fin.val h))
  Fintype.ofFinite _

noncomputable scoped instance fintypeIdx {d' : ℕ} (e : Fin d' → ℕ) (m : ℕ) :
    Fintype {p : Fin d' × ℕ // p.2 + e p.1 ≤ m} :=
  let bound : {p : Fin d' × ℕ // p.2 + e p.1 ≤ m} → Fin d' × Fin (m + 1) :=
    fun p => (p.val.1, ⟨p.val.2, by have := p.property; omega⟩)
  haveI : Finite {p : Fin d' × ℕ // p.2 + e p.1 ≤ m} := Finite.of_injective bound
    (fun a b h => Subtype.ext (Prod.ext (congrArg (fun q : Fin d' × Fin (m + 1) => q.1) h)
      (congrArg (fun q : Fin d' × Fin (m + 1) => q.2.val) h)))
  Fintype.ofFinite _

theorem card_idx {d' : ℕ} (e : Fin d' → ℕ) (m : ℕ) :
    Fintype.card {p : Fin d' × ℕ // p.2 + e p.1 ≤ m}
      = ∑ σ ∈ (Finset.univ : Finset (Fin d')).filter (fun σ => e σ ≤ m), (m + 1 - e σ) := by
  let bounds (σ : Fin d') : {j : ℕ // j + e σ ≤ m} ≃ Fin (m + 1 - e σ) :=
    ⟨fun j => ⟨j, by have := j.property; omega⟩, fun j => ⟨j, by have := j.isLt; omega⟩,
      fun _ => rfl, fun _ => rfl⟩
  let code := (Equiv.subtypeProdEquivSigmaSubtype (fun (σ : Fin d') j => j + e σ ≤ m)).trans
    (Equiv.sigmaCongrRight bounds)
  rw [Fintype.card_congr code, Fintype.card_sigma, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Fintype.card_fin]
  split_ifs <;> omega

end PDAux2Fae

theorem _root_.AlgebraicCurve.ell_nsmul_eq_card_of_flagAdaptedBasisAt {K F : Type*} [Field K]
  [Field F] [Algebra K F]
    (x : F) (D : Divisor K F) (hD : ∀ v : Place K F, D v = max 0 (-v.ord x))
    {d' : ℕ} (y : Fin d' → F) (e : Fin d' → ℕ)
    (hyL : ∀ σ, y σ ∈ LSpace ((e σ) • D))
    (m : ℕ) [FiniteDimensional K ↥(LSpace (m • D))]
    (hspan : (LSpace (m • D) : Submodule K F)
      ≤ Submodule.span K {z | ∃ σ j, j + e σ ≤ m ∧ z = x ^ j * y σ})
    (hLI : LinearIndependent K
      (fun p : {p : Fin d' × ℕ // p.2 + e p.1 ≤ m} => x ^ p.val.2 * y p.val.1)) :
    ell (m • D)
      = ∑ σ ∈ (Finset.univ : Finset (Fin d')).filter (fun σ => e σ ≤ m), (m + 1 - e σ) := by
  let J := {p : Fin d' × ℕ // p.2 + e p.1 ≤ m}
  let S := LSpace (m • D)
  let : Fintype J := PDAux2Fae.fintypeIdx e m
  let b (p : J) : S := ⟨x ^ p.val.2 * y p.val.1, by
    apply lSpace_mono _ (PDAux2Fae.pow_mul_mem_lSpace_nsmul x D hD (hyL p.val.1) p.val.2)
    intro v
    simp only [smul_apply]
    exact nsmul_le_nsmul_left ((hD v).symm ▸ le_max_left 0 (-v.ord x)) p.property⟩
  have hbi : LinearIndependent K b := LinearIndependent.of_comp S.subtype hLI
  have hbs : ⊤ ≤ Submodule.span K (Set.range b) := by
    apply (Submodule.map_le_map_iff_of_injective S.subtype_injective _ _).mp
    rw [Submodule.map_subtype_top, Submodule.map_span, ← Set.range_comp]
    apply hspan.trans (Submodule.span_mono ?_)
    rintro _ ⟨σ, j, hj, rfl⟩
    exact ⟨⟨(σ, j), hj⟩, rfl⟩
  exact (Module.finrank_eq_card_basis (Module.Basis.mk hbi hbs)).trans (PDAux2Fae.card_idx e m)
end AlgebraicCurves.Cohomology.RiemannRoch.Proofs.Ell_nsmul_eq_card_of_flagAdaptedBasisAt
end ProofImplementation
