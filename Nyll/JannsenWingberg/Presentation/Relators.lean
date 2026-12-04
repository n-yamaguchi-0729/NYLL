/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Profinite.ProfinitePower
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Relators for the Jannsen–Wingberg presentation over `ℚ_p`

The tame relation uses arithmetic Frobenius and left conjugation. The wild relation is
written using the inverse cyclotomic coefficients and ordered products of
`padic_AbsoluteGalois_Simplification.tex`, Definition 1 and the `ℚ_p` corollary.
-/

@[expose] public section

noncomputable section

namespace JannsenWingberg

open ClassFormation

variable (p : ℕ) [Fact p.Prime]

/-- The integer `p - 1` is a unit in `ℤ_p`. -/
theorem isUnit_padic_pred : IsUnit ((p - 1 : ℕ) : ℤ_[p]) := by
  apply isUnit_padic_natCast p (p - 1)
  have hp : p.Prime := Fact.out
  exact fun h => (Nat.not_le_of_gt (Nat.sub_lt hp.pos Nat.one_pos))
    (Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) h)

/-- The exponent with coordinate `1 / (p - 1)` at `p` and zero at every other prime. -/
def normExponent : ZHat :=
  primeExponent ⟨p, Fact.out⟩ ((isUnit_padic_pred p).unit⁻¹ : ℤ_[p]ˣ)

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [T2Space H] [TotallyDisconnectedSpace H]

/-- The power of an element by a `p`-adic exponent, supported at `p` in `ℤ̂`. -/
def padicPower (x : G) (a : ℤ_[p]) : G :=
  profinitePower x (primeExponent ⟨p, Fact.out⟩ a)

private theorem one_padicPower (a : ℤ_[p]) : padicPower p (1 : G) a = 1 :=
  one_profinitePower _

private theorem map_padicPower (f : G →ₜ* H) (x : G) (a : ℤ_[p]) :
    f (padicPower p x a) = padicPower p (f x) a :=
  map_profinitePower f x _

/-- The angle-bracket word in the wild relation. -/
def angleWord (h : ℤ_[p]ˣ) (x τ : G) : G :=
  profinitePower
    (((List.range (p - 1)).map
      (fun i => padicPower p x ((↑(h⁻¹) : ℤ_[p]) ^ i) * τ)).prod)
    (normExponent p)

/-- The angle-bracket word at the identity is the normalized power of `τ ^ (p - 1)`. -/
theorem angleWord_one (h : ℤ_[p]ˣ) (τ : G) :
    angleWord p h 1 τ = (profinitePower τ (normExponent p)) ^ (p - 1) := by
  simp only [angleWord, one_padicPower, one_mul, List.map_const', List.length_range,
    List.prod_replicate, profinitePower_pow]

/-- The curly-bracket word in the definition of `y₁`, with inverse cyclotomic value `b` of `ρ`. -/
def curlyWord (b : ℤ_[p]ˣ) (x ρ : G) : G :=
  profinitePower
    (((List.range (p - 1)).map (fun i => padicPower p x (↑b ^ i) * ρ ^ 2)).prod)
    (normExponent p)

/-- Evaluation of the angle-bracket word commutes with continuous homomorphisms. -/
theorem map_angleWord (f : G →ₜ* H) (h : ℤ_[p]ˣ) (x τ : G) :
    f (angleWord p h x τ) = angleWord p h (f x) (f τ) := by
  have hmap : (f ∘ fun i : ℕ => padicPower p x ((↑(h⁻¹) : ℤ_[p]) ^ i) * τ) =
      fun i : ℕ => padicPower p (f x) ((↑(h⁻¹) : ℤ_[p]) ^ i) * f τ := by
    funext i
    simp only [Function.comp_apply, map_mul, map_padicPower]
  simp only [angleWord, map_profinitePower, map_list_prod, List.map_map, hmap]

/-- Evaluation of the curly-bracket word commutes with continuous homomorphisms. -/
theorem map_curlyWord (f : G →ₜ* H) (b : ℤ_[p]ˣ) (x ρ : G) :
    f (curlyWord p b x ρ) = curlyWord p b (f x) (f ρ) := by
  have hmap : (f ∘ fun i : ℕ => padicPower p x (↑b ^ i) * ρ ^ 2) =
      fun i : ℕ => padicPower p (f x) (↑b ^ i) * f ρ ^ 2 := by
    funext i
    simp only [Function.comp_apply, map_mul, map_pow, map_padicPower]
  simp only [curlyWord, map_profinitePower, map_list_prod, List.map_map, hmap]

/-- The element `y₁` of the Jannsen–Wingberg wild relation over `ℚ_p`. -/
def wildAuxiliary (h : ℤ_[p]ˣ) (σ τ x₁ : G) : G :=
  let π₂ := primeIdempotent ⟨2, Nat.prime_two⟩
  let σ₂ := profinitePower σ π₂
  let τ₂ := profinitePower τ π₂
  let a := τ₂ ^ (p + 1)
  let b := σ₂ * τ₂ ^ ((p - 1) / 2)
  let c := τ₂ ^ ((p + 1) / 2)
  let h₂ := h ^ (zHatReduction (p - 1) (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) π₂).val
  let u := curlyWord p ((h₂⁻¹) ^ (p + 1)) x₁ a
  let v := curlyWord p ((h₂⁻¹) ^ ((p - 1) / 2)) u b
  (a * x₁ * a⁻¹) * (b * u * b⁻¹) * ((σ₂ * c) * v * (σ₂ * c)⁻¹) * (c * v * c⁻¹)

/-- The wild relator over `ℚ_p`, with `y₁` as the explicit auxiliary word. -/
def wildRelator (h : ℤ_[p]ˣ) (σ τ x₀ x₁ : G) : G :=
  let y₁ := wildAuxiliary p h σ τ x₁
  (σ * x₀ * σ⁻¹)⁻¹ * (angleWord p h x₀ τ * x₁ ^ p * (x₁ * y₁ * x₁⁻¹ * y₁⁻¹))

/-- When the two wild variables are trivial, the wild relator reduces to the angle word. -/
theorem wildRelator_one_one (h : ℤ_[p]ˣ) (σ τ : G) :
    wildRelator p h σ τ 1 1 = angleWord p h 1 τ := by
  simp only [wildRelator, one_pow, one_mul, mul_one, inv_one, mul_inv_cancel]

/-- The explicit auxiliary word is natural in the profinite group. -/
theorem map_wildAuxiliary (f : G →ₜ* H) (h : ℤ_[p]ˣ) (σ τ x₁ : G) :
    f (wildAuxiliary p h σ τ x₁) = wildAuxiliary p h (f σ) (f τ) (f x₁) := by
  simp only [wildAuxiliary, map_mul, map_inv, map_pow, map_profinitePower, map_curlyWord]

/-- The wild relator is natural in the profinite group. -/
theorem map_wildRelator (f : G →ₜ* H) (h : ℤ_[p]ˣ) (σ τ x₀ x₁ : G) :
    f (wildRelator p h σ τ x₀ x₁) = wildRelator p h (f σ) (f τ) (f x₀) (f x₁) := by
  simp only [wildRelator, map_mul, map_inv, map_pow, map_angleWord, map_wildAuxiliary]

end JannsenWingberg
