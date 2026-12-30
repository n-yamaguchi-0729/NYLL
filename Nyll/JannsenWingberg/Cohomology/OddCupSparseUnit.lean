/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Cohomology.OddCupTwistedUnit

/-! # The first two corners of the odd-rank sparse coefficient -/

public section

open scoped BigOperators MonoidAlgebra

namespace JannsenWingberg

private theorem isUnit_patch_of_localInverse {A : Type*} [Ring A] (e x y : A)
    (he : e * e = e) (hc : ∀ z, e * z = z * e) (hx : x * e = x)
    (hxy : x * y = e) (hyx : y * x = e) : IsUnit (x + (1 - e)) := by
  let c := 1 - e
  have hEc : e * c = 0 := by
    change e * (1 - e) = 0
    rw [mul_sub, mul_one, he, sub_self]
  have hcE : c * e = 0 := by
    change (1 - e) * e = 0
    rw [sub_mul, one_mul, he, sub_self]
  have hcc : c * c = c := by
    change c * (1 - e) = c
    rw [mul_sub, mul_one, hcE, sub_zero]
  have hcx : c * x = 0 := by
    change (1 - e) * x = 0
    rw [sub_mul, one_mul, hc, hx, sub_self]
  have hxc : x * c = 0 := by
    change x * (1 - e) = 0
    rw [mul_sub, mul_one, hx, sub_self]
  have hyEc : (y * e) * c = 0 := by rw [mul_assoc, hEc, mul_zero]
  have hcyE : c * (y * e) = 0 := by
    change (1 - e) * (y * e) = 0
    rw [sub_mul, one_mul, ← mul_assoc, hc y, mul_assoc, he, sub_self]
  have hxyE : x * (y * e) = e := by rw [← mul_assoc, hxy, he]
  have hyEx : (y * e) * x = e := by rw [mul_assoc, hc x, hx, hyx]
  have hesum : e + c = 1 := by
    change e + (1 - e) = 1
    abel
  refine ⟨⟨x + c, y * e + c, ?_, ?_⟩, rfl⟩
  · rw [add_mul, mul_add, mul_add, hxyE, hxc, hcyE, hcc, add_zero, zero_add, hesum]
  · rw [add_mul, mul_add, mul_add, hyEx, hyEc, hcx, hcc, add_zero, zero_add, hesum]

private theorem isUnit_add_of_patches {A : Type*} [Ring A] (e x y : A)
    (he : e * e = e) (hx : x * e = x) (hy : (1 - e) * y = y)
    (hu : IsUnit (x + (1 - e))) (hv : IsUnit (y + e)) : IsUnit (x + y) := by
  have hEc : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he, sub_self]
  have hcE : (1 - e) * e = 0 := by rw [sub_mul, one_mul, he, sub_self]
  have hey : e * y = 0 := by
    calc
      e * y = e * ((1 - e) * y) := by rw [hy]
      _ = 0 := by rw [← mul_assoc, hEc, zero_mul]
  have hxy : x * y = 0 := by
    calc
      x * y = (x * e) * y := by rw [hx]
      _ = 0 := by rw [mul_assoc, hey, mul_zero]
  have h := hu.mul hv
  rwa [add_mul, mul_add, mul_add, hxy, hx, hy, hcE, zero_add, add_zero] at h

variable {R G : Type*} [CommRing R] [Group G]

/-- The actual first two skew terms of the sparse coefficient have polynomial
inverses on their respective corners. If the two nested projectors are central,
the only remaining unit input is the terminal term patched by the other corners. -/
theorem isUnit_sparse_skew_of_terminal_corner
    (η : G →* Rˣ) (u₁ u₂ : G) (n : ℕ) (w : R)
    (hu₁ : u₁ ^ n = 1) (hu₂ : u₂ ^ n = 1) (hw : w * (n : R) = 1)
    (c₁ c₂ : Rˣ) (tail : R[G]) :
    let θ (u : G) := MonoidAlgebra.single (u ^ 2) (↑(η u)⁻¹ : R)
    let E (u : G) := w • ∑ j ∈ Finset.range n, θ u ^ j
    let δ (u : G) := MonoidAlgebra.single u (1 : R) -
      twistedGroupAlgebraStar η (MonoidAlgebra.single u 1)
    let E₁ := E u₁
    let E₁₂ := E u₂ * E₁
    (∀ z : R[G], E₁ * z = z * E₁) →
    (∀ z : R[G], E₁₂ * z = z * E₁₂) →
    IsUnit (tail * E₁₂ + (1 - E₁₂)) →
    IsUnit (((c₁ : R) • δ u₁) + ((c₂ : R) • (δ u₂ * E₁)) + tail * E₁₂) := by
  intro θ E δ E₁ E₁₂ hCentral₁ hCentral₁₂ hTail
  let T (u : G) := w • ∑ j ∈ Finset.range n, j • θ u ^ j
  let v (u : G) := ((1 - E u) * T u) * MonoidAlgebra.single u (↑(η u)⁻¹ : R)
  obtain ⟨hE₁, hδ₁, _, h₁right, h₁left⟩ :=
    twistedBasisDifference_inverse_off_projector η u₁ n w hu₁ hw
  obtain ⟨hE₂, hδ₂, _, h₂right, h₂left⟩ :=
    twistedBasisDifference_inverse_off_projector η u₂ n w hu₂ hw
  change E₁ * E₁ = E₁ at hE₁
  change E u₂ * E u₂ = E u₂ at hE₂
  change δ u₁ * E₁ = 0 at hδ₁
  change δ u₂ * E u₂ = 0 at hδ₂
  change δ u₁ * v u₁ = 1 - E₁ at h₁right
  change v u₁ * δ u₁ = 1 - E₁ at h₁left
  change δ u₂ * v u₂ = 1 - E u₂ at h₂right
  change v u₂ * δ u₂ = 1 - E u₂ at h₂left
  let F₁ := 1 - E₁
  let F₂ := E₁ - E₁₂
  let d₁ := (c₁ : R) • δ u₁
  let d₂ := (c₂ : R) • (δ u₂ * E₁)
  let d₃ := tail * E₁₂
  have hF₁ : F₁ * F₁ = F₁ := by
    change (1 - E₁) * (1 - E₁) = 1 - E₁
    rw [mul_sub, mul_one, sub_mul, one_mul, hE₁, sub_self, sub_zero]
  have hF₂eq : F₂ = (1 - E u₂) * E₁ := by
    change E₁ - E u₂ * E₁ = _
    rw [sub_mul, one_mul]
  have hmove (x y : R[G]) : (x * E₁) * (y * E₁) = (x * y) * E₁ := by
    calc
      (x * E₁) * (y * E₁) = (x * (E₁ * y)) * E₁ := by simp only [mul_assoc]
      _ = (x * y) * (E₁ * E₁) := by rw [hCentral₁ y]; simp only [mul_assoc]
      _ = _ := by rw [hE₁]
  have hF₂ : F₂ * F₂ = F₂ := by
    have h : (1 - E u₂) * (1 - E u₂) = 1 - E u₂ := by
      rw [mul_sub, mul_one, sub_mul, one_mul, hE₂, sub_self, sub_zero]
    rw [hF₂eq, hmove, h]
  have hCentralF₁ (x : R[G]) : F₁ * x = x * F₁ := by
    change (1 - E₁) * x = x * (1 - E₁)
    rw [sub_mul, mul_sub, one_mul, mul_one, hCentral₁]
  have hCentralF₂ (x : R[G]) : F₂ * x = x * F₂ := by
    change (E₁ - E₁₂) * x = x * (E₁ - E₁₂)
    rw [sub_mul, mul_sub, hCentral₁, hCentral₁₂]
  have hscale (c : Rˣ) (x y : R[G]) : ((c : R) • x) * ((↑c⁻¹ : R) • y) = x * y := by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Units.mul_inv, one_smul]
  have hscale' (c : Rˣ) (x y : R[G]) : ((↑c⁻¹ : R) • x) * ((c : R) • y) = x * y := by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Units.inv_mul, one_smul]
  have hd₁ : d₁ * F₁ = d₁ := by
    change ((c₁ : R) • δ u₁) * (1 - E₁) = (c₁ : R) • δ u₁
    rw [Algebra.smul_mul_assoc, mul_sub, mul_one, hδ₁, sub_zero]
  have hd₂ : d₂ * F₂ = d₂ := by
    change ((c₂ : R) • (δ u₂ * E₁)) * F₂ = (c₂ : R) • (δ u₂ * E₁)
    rw [hF₂eq, Algebra.smul_mul_assoc, hmove, mul_sub, mul_one, hδ₂, sub_zero]
  have hPatch₁ : IsUnit (d₁ + (1 - F₁)) := by
    apply isUnit_patch_of_localInverse F₁ d₁ ((↑c₁⁻¹ : R) • v u₁) hF₁ hCentralF₁ hd₁
    · change ((c₁ : R) • δ u₁) * ((↑c₁⁻¹ : R) • v u₁) = F₁
      rw [hscale, h₁right]
    · change ((↑c₁⁻¹ : R) • v u₁) * ((c₁ : R) • δ u₁) = F₁
      rw [hscale', h₁left]
  have hPatch₂ : IsUnit (d₂ + (1 - F₂)) := by
    apply isUnit_patch_of_localInverse F₂ d₂ ((↑c₂⁻¹ : R) • (v u₂ * E₁))
      hF₂ hCentralF₂ hd₂
    · change ((c₂ : R) • (δ u₂ * E₁)) * ((↑c₂⁻¹ : R) • (v u₂ * E₁)) = F₂
      rw [hscale, hmove, h₂right, hF₂eq]
    · change ((↑c₂⁻¹ : R) • (v u₂ * E₁)) * ((c₂ : R) • (δ u₂ * E₁)) = F₂
      rw [hscale', hmove, h₂left, hF₂eq]
  have hF₂F₁ : F₂ * F₁ = 0 := by
    rw [hF₂eq]
    change ((1 - E u₂) * E₁) * (1 - E₁) = 0
    rw [mul_assoc, mul_sub, mul_one, hE₁, sub_self, mul_zero]
  have hF₂F₃ : F₂ * E₁₂ = 0 := by
    rw [hF₂eq]
    change ((1 - E u₂) * E₁) * (E u₂ * E₁) = 0
    rw [hmove, sub_mul, one_mul, hE₂, sub_self, zero_mul]
  have hTail' : IsUnit ((d₃ + F₁) + F₂) := by
    have h : (d₃ + F₁) + F₂ = d₃ + (1 - E₁₂) := by
      change d₃ + (1 - E₁) + (E₁ - E₁₂) = _
      abel
    rw [h]
    exact hTail
  have hSupp : (1 - F₂) * (d₃ + F₁) = d₃ + F₁ := by
    have h : F₂ * d₃ = 0 := by
      change F₂ * (tail * E₁₂) = 0
      rw [← mul_assoc, hCentralF₂ tail, mul_assoc, hF₂F₃, mul_zero]
    rw [sub_mul, one_mul, mul_add, h, hF₂F₁, add_zero, sub_zero]
  have hRest : IsUnit ((d₂ + d₃) + F₁) := by
    rw [add_assoc]
    exact isUnit_add_of_patches F₂ d₂ (d₃ + F₁) hF₂ hd₂ hSupp hPatch₂ hTail'
  have hSupp' : (1 - F₁) * (d₂ + d₃) = d₂ + d₃ := by
    have h : 1 - F₁ = E₁ := by
      change 1 - (1 - E₁) = _
      abel
    rw [h, mul_add]
    have h₂ : E₁ * d₂ = d₂ := by
      change E₁ * ((c₂ : R) • (δ u₂ * E₁)) = _
      rw [Algebra.mul_smul_comm, ← mul_assoc, hCentral₁ (δ u₂), mul_assoc, hE₁]
    have h₃ : E₁ * d₃ = d₃ := by
      change E₁ * (tail * (E u₂ * E₁)) = _
      rw [← mul_assoc, hCentral₁ tail, mul_assoc, ← mul_assoc E₁, hCentral₁ (E u₂),
        mul_assoc (E u₂), hE₁]
    rw [h₂, h₃]
  change IsUnit ((d₁ + d₂) + d₃)
  rw [add_assoc]
  exact isUnit_add_of_patches F₁ d₁ (d₂ + d₃) hF₁ hd₁ hSupp' hPatch₁ hRest

end JannsenWingberg
