/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dual.Defs

/-! # Equivariant half-form correction for a split Lagrangian -/

public section

namespace ProCGroups.FiniteAlgebra

universe u v w t

variable {R : Type u} [CommRing R]
variable {L : Type v} [AddCommGroup L] [Module R L] [Module.IsReflexive R L]
variable {M : Type w} [AddCommGroup M] [Module R M]
variable {G : Type t}

local notation "D" => Module.Dual R L

private theorem exists_equivariant_isotropic_section
    (b : LinearMap.BilinForm R M) (hb : b.IsAlt) (i : L →ₗ[R] M)
    (q : M →ₗ[R] D) (hq : ∀ x m, q m x = b (i x) m) (hqi : ∀ x, q (i x) = 0)
    (j : D →ₗ[R] M) (hj : Function.RightInverse j q) (half : R) (hhalf : half + half = 1)
    (ρL : G → L ≃ₗ[R] L) (ρM : G → M ≃ₗ[R] M) (ρD : G → D ≃ₗ[R] D) (η : G → R)
    (hD : ∀ g f x, ρD g f (ρL g x) = η g * f x)
    (hB : ∀ g x y, b (ρM g x) (ρM g y) = η g * b x y)
    (hiG : ∀ g x, i (ρL g x) = ρM g (i x)) (hjG : ∀ g f, j (ρD g f) = ρM g (j f)) :
    ∃ j₀ : D →ₗ[R] M, Function.RightInverse j₀ q ∧
      (∀ f f', b (j₀ f) (j₀ f') = 0) ∧ ∀ g f, j₀ (ρD g f) = ρM g (j₀ f) := by
  let c : D →ₗ[R] Module.Dual R D := half • b.compl₁₂ j j
  let a : D →ₗ[R] L := (Module.evalEquiv R L).symm.toLinearMap.comp c
  have ha (f f' : D) : f' (a f) = half * b (j f) (j f') :=
    Module.apply_evalEquiv_symm_apply R L f' (c f)
  have haG (g : G) (f : D) : a (ρD g f) = ρL g (a f) := by
    apply (Module.evalEquiv R L).injective
    ext f'
    obtain ⟨k, rfl⟩ := (ρD g).surjective f'
    change ρD g k (a (ρD g f)) = ρD g k (ρL g (a f))
    rw [ha, hD, ha, hjG, hjG, hB]
    exact mul_left_comm _ _ _
  let j₀ := j - i.comp a
  have hj₀ (f : D) : q (j₀ f) = f := by
    change q (j f - i (a f)) = f
    rw [map_sub, hj, hqi, sub_zero]
  have hII (x y : L) : b (i x) (i y) = 0 := by
    rw [← hq, hqi]
    rfl
  have hIJ (x : L) (f : D) : b (i x) (j f) = f x := by rw [← hq, hj]
  refine ⟨j₀, hj₀, ?_, ?_⟩
  · intro f f'
    change b (j f - i (a f)) (j f' - i (a f')) = 0
    simp only [map_sub, LinearMap.sub_apply, hII]
    rw [← hb.neg_eq (i (a f')) (j f), hIJ, hIJ, ha, ha, ← hb.neg_eq (j f) (j f')]
    calc
      _ = (1 - (half + half)) * b (j f) (j f') := by ring
      _ = 0 := by rw [hhalf, sub_self, zero_mul]
  · intro g f
    change j (ρD g f) - i (a (ρD g f)) = ρM g (j f - i (a f))
    rw [hjG, haG, hiG, map_sub]

/-- A split equivariant Lagrangian has an equivariant hyperbolic isometry. The twist is
expressed by the two balance identities on the form and on the dual action. -/
theorem exists_equivariant_hyperbolic_isometry_of_split_lagrangian
    (b : LinearMap.BilinForm R M) (hb : b.IsAlt) (i : L →ₗ[R] M) (hi : Function.Injective i)
    (hExact : (b.flip.compl₂ i).ker = i.range)
    (j : D →ₗ[R] M) (hj : Function.RightInverse j (b.flip.compl₂ i))
    (half : R) (hhalf : half + half = 1)
    (ρL : G → L ≃ₗ[R] L) (ρM : G → M ≃ₗ[R] M) (ρD : G → D ≃ₗ[R] D) (η : G → R)
    (hD : ∀ g f x, ρD g f (ρL g x) = η g * f x)
    (hB : ∀ g x y, b (ρM g x) (ρM g y) = η g * b x y)
    (hiG : ∀ g x, i (ρL g x) = ρM g (i x)) (hjG : ∀ g f, j (ρD g f) = ρM g (j f)) :
    ∃ e : (L × D) ≃ₗ[R] M,
      (∀ x, e (x, 0) = i x) ∧
      (∀ g x f, e (ρL g x, ρD g f) = ρM g (e (x, f))) ∧
      ∀ x y : L × D, b (e x) (e y) = y.2 x.1 - x.2 y.1 := by
  let q := b.flip.compl₂ i
  have hq (x : L) (m : M) : q m x = b (i x) m := rfl
  have hqi (x : L) : q (i x) = 0 := by
    apply LinearMap.mem_ker.mp
    rw [hExact]
    exact ⟨x, rfl⟩
  obtain ⟨j₀, hj₀, hIso, hj₀G⟩ :=
    exists_equivariant_isotropic_section b hb i q hq hqi j hj half hhalf ρL ρM ρD η hD hB hiG hjG
  let k := i.coprod j₀
  have hqk (x : L × D) : q (k x) = x.2 := by
    change q (i x.1 + j₀ x.2) = x.2
    rw [map_add, hqi, hj₀, zero_add]
  have hk : Function.Bijective k := by
    constructor
    · intro x y hxy
      have h₂ : x.2 = y.2 := (hqk x).symm.trans ((congrArg q hxy).trans (hqk y))
      apply Prod.ext _ h₂
      apply hi
      change i x.1 + j₀ x.2 = i y.1 + j₀ y.2 at hxy
      rw [h₂] at hxy
      exact add_right_cancel hxy
    · intro m
      have hm : m - j₀ (q m) ∈ i.range := by
        rw [← hExact]
        apply LinearMap.mem_ker.mpr
        change q (m - j₀ (q m)) = 0
        rw [map_sub, hj₀, sub_self]
      obtain ⟨x, hx⟩ := hm
      refine ⟨(x, q m), ?_⟩
      change i x + j₀ (q m) = m
      rw [hx, sub_add_cancel]
  let e := LinearEquiv.ofBijective k hk
  refine ⟨e, ?_, ?_, ?_⟩
  · intro x
    change i x + j₀ 0 = i x
    rw [map_zero, add_zero]
  · intro g x f
    change i (ρL g x) + j₀ (ρD g f) = ρM g (i x + j₀ f)
    rw [hiG, hj₀G, map_add]
  · intro x y
    have hII (u v : L) : b (i u) (i v) = 0 := by
      rw [← hq, hqi]
      rfl
    have hIJ (u : L) (f : D) : b (i u) (j₀ f) = f u := by rw [← hq, hj₀]
    change b (i x.1 + j₀ x.2) (i y.1 + j₀ y.2) = y.2 x.1 - x.2 y.1
    simp only [map_add, LinearMap.add_apply, hII, hIso, zero_add, add_zero]
    rw [← hb.neg_eq (i y.1) (j₀ x.2), hIJ, hIJ, sub_eq_add_neg]
    exact add_comm _ _

end ProCGroups.FiniteAlgebra
