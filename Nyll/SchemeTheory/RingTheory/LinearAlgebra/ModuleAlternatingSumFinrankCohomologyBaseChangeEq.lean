/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.TensorProduct.Finite
public import Nyll.SchemeTheory.HomologicalAlgebra.ModuleProjectiveComplexQuasiIso
public import Nyll.SchemeTheory.HomologicalAlgebra.ModuleQuasiIsoBaseChange
public import Nyll.SchemeTheory.HomologicalAlgebra.ModuleFinrankAddAlternatingSumFinrankEq
import Nyll.SchemeTheory.RingTheory.LinearAlgebra.LinearMapKerLinearEquivQuotientLinearEquiv
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Euler characteristics of field fibres of a bounded flat complex
-/

@[expose] public section

universe u

open scoped TensorProduct

namespace Module

private theorem transportQuotient {A M N H : Type u} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup H] [Module A H]
    (P : Submodule A M) (Q : Submodule A N) (e : (M ⧸ P) ≃ₗ[A] N ⧸ Q)
    (π : N →ₗ[A] H) (onto : Function.Surjective π) (ker : LinearMap.ker π = Q) :
    ∃ p : M →ₗ[A] H, Function.Surjective p ∧ LinearMap.ker p = P := by
  subst Q
  let iso := e.trans (π.quotKerEquivOfSurjective onto)
  refine ⟨iso.toLinearMap.comp P.mkQ, iso.surjective.comp P.mkQ_surjective, ?_⟩
  ext x
  change iso (P.mkQ x) = 0 ↔ x ∈ P
  rw [map_eq_zero_iff _ iso.injective, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

private theorem compareEuler
    {R : Type u} [Field R] {C D : ℕ → Type u}
    [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)] [∀ n, AddCommGroup (D n)] [∀ n, Module R (D n)]
    (dC : ∀ n, C n →ₗ[R] C (n + 1)) (dD : ∀ n, D n →ₗ[R] D (n + 1)) (f : ∀ n, C n →ₗ[R] D n)
    (hf : ∀ (n : ℕ) (x : C n), f (n + 1) (dC n x) = dD n (f n x))
    (hdD : ∀ (n : ℕ) (x : D n), dD (n + 1) (dD n x) = 0)
    (h0inj : ∀ x : C 0, dC 0 x = 0 → f 0 x = 0 → x = 0)
    (h0surj : ∀ y : D 0, dD 0 y = 0 → ∃ x : C 0, dC 0 x = 0 ∧ f 0 x = y)
    (hinj : ∀ (i : ℕ) (x : C (i + 1)), dC (i + 1) x = 0 →
      f (i + 1) x ∈ LinearMap.range (dD i) → x ∈ LinearMap.range (dC i))
    (hsurj : ∀ (i : ℕ) (y : D (i + 1)), dD (i + 1) y = 0 →
      ∃ x : C (i + 1), dC (i + 1) x = 0 ∧ f (i + 1) x - y ∈ LinearMap.range (dD i))
    (sq : ∀ i, dC (i + 1) ∘ₗ dC i = 0) [∀ i, Module.Finite R (C i)]
    (n : ℕ) (bounded : ∀ i, n < i → Subsingleton (C i))
    (H0 : Type u) [AddCommGroup H0] [Module R H0] (e₀ : H0 ≃ₗ[R] LinearMap.ker (dD 0))
    (H : ℕ → Type u) [∀ i, AddCommGroup (H i)] [∀ i, Module R (H i)]
    (π : ∀ i, LinearMap.ker (dD (i + 1)) →ₗ[R] H i) (onto : ∀ i, Function.Surjective (π i))
    (ker : ∀ i, LinearMap.ker (π i) =
      (LinearMap.range (dD i)).comap (LinearMap.ker (dD (i + 1))).subtype) :
    (Module.finrank R H0 : ℤ) + ∑ i ∈ Finset.range n, (-1 : ℤ) ^ (i + 1) *
      (Module.finrank R (H i) : ℤ) =
      ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (Module.finrank R (C i) : ℤ) := by
  obtain ⟨⟨u, _⟩, positive⟩ :=
    LinearMap.exists_ker_linearEquiv_and_quotient_linearEquiv_of_elementwise_quasiIso
      dC dD f hf (fun i x => LinearMap.congr_fun (sq i) x) hdD
      h0inj h0surj hinj hsurj
  choose project image kernel using fun i =>
    transportQuotient _ _ (positive i).choose (π i) (onto i) (ker i)
  exact Module.finrank_add_alternatingSum_finrank_eq_of_finite_complex R
    C dC sq n bounded H0 (e₀.trans u.symm) H project image kernel

theorem exists_forall_alternatingSum_finrank_cohomology_baseChange_eq_of_flat_complex_of_isLocalRing
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (C : ℕ → Type u) [∀ i, AddCommGroup (C i)] [∀ i, Module R (C i)] [∀ i, Module.Flat R (C i)]
    (d : ∀ i, C i →ₗ[R] C (i + 1)) (hdd : ∀ i, d (i + 1) ∘ₗ d i = 0)
    (n : ℕ) (hbdd : ∀ i, n < i → Subsingleton (C i))
    (hfin0 : Module.Finite R (LinearMap.ker (d 0)))
    (hfin : ∀ i, Module.Finite R
      (LinearMap.ker (d (i + 1)) ⧸ (LinearMap.range (d i)).comap (LinearMap.ker (d (i +
        1))).subtype)) :
    ∃ χ₀ : ℤ, ∀ (A : Type u) [Field A] [Algebra R A]
      (H0 : Type u) [AddCommGroup H0] [Module A H0] (_e₀ : H0 ≃ₗ[A] LinearMap.ker ((d
        0).baseChange A))
      (H : ℕ → Type u) [∀ i, AddCommGroup (H i)] [∀ i, Module A (H i)]
      (φ : ∀ i, LinearMap.ker ((d (i + 1)).baseChange A) →ₗ[A] H i)
      (_hφ : ∀ i, Function.Surjective (φ i))
      (_hφker : ∀ i, LinearMap.ker (φ i) =
        (LinearMap.range ((d i).baseChange A)).comap (LinearMap.ker ((d (i + 1)).baseChange
          A)).subtype),
      (Module.finrank A H0 : ℤ) + ∑ i ∈ Finset.range n, (-1 : ℤ) ^ (i + 1) * (Module.finrank A (H
        i) : ℤ) = χ₀ := by
  obtain ⟨K, addK, moduleK, finiteK, projectiveK, δ, square, bound, ψ, comm,
     inj₀, surj₀, inj, surj⟩ :=
    Module.exists_projective_complex_quasiIso_of_flat_complex R C d hdd n hbdd hfin0 hfin
  let χ := ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i * (Module.finrank R (K i) : ℤ)
  refine ⟨χ, ?_⟩
  intro A _ _ H0 _ _ e₀ H _ _ π onto ker
  have : ∀ i, Module.Flat R (K i) := fun i => inferInstance
  obtain ⟨a, b, c, e⟩ := Module.quasiIso_baseChange_of_quasiIso_of_flat
    R K δ square C d hdd n bound hbdd ψ comm inj₀ surj₀ inj surj A
  let Δ (i : ℕ) := (δ i).baseChange A
  let D (i : ℕ) := (d i).baseChange A
  have sq (i : ℕ) : Δ (i + 1) ∘ₗ Δ i = 0 := by
    simp only [Δ, ← LinearMap.baseChange_comp, square, LinearMap.baseChange_zero]
  have sq' (i : ℕ) : D (i + 1) ∘ₗ D i = 0 := by
    simp only [D, ← LinearMap.baseChange_comp, hdd, LinearMap.baseChange_zero]
  have : ∀ i, Module.Finite A (A ⊗[R] K i) := fun i => inferInstance
  have bounded (i : ℕ) (hi : n < i) : Subsingleton (A ⊗[R] K i) := by
    have := bound i hi
    infer_instance
  refine (compareEuler
      (C := fun i => A ⊗[R] K i) (D := fun i => A ⊗[R] C i)
      Δ D (fun i => (ψ i).baseChange A) (fun i x => by
        have eq := congrArg (LinearMap.baseChange A) (comm i).symm
        rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at eq
        exact LinearMap.congr_fun eq x)
      (fun i x => LinearMap.congr_fun (sq' i) x) a b c e sq n bounded H0 e₀ H π onto ker).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have : Module.Free R (K i) := Module.free_of_flat_of_isLocalRing
  rw [Module.finrank_baseChange]

end Module
