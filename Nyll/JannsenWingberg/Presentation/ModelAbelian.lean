/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Presentation.Model
public import Nyll.JannsenWingberg.Tame.Teichmuller
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # The Jannsen–Wingberg relators in abelian quotients

In an abelian target the tame relation gives `τ ^ (p - 1) = 1`. The primitive
cyclotomic coefficient cancels the wild angle word, so the wild relation becomes
`x₀ = x₁ ^ p`.
-/

@[expose] public section

noncomputable section

namespace JannsenWingberg

open ClassFormation
open scoped BigOperators

variable (p : ℕ) [Fact p.Prime]
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]

private theorem primeExponent_add (q : Nat.Primes) [Fact q.val.Prime] (a b : ℤ_[q.val]) :
    primeExponent q (a + b) = primeExponent q a + primeExponent q b := by
  classical
  let e := zHatRingEquivProfiniteIntegerPrimeProduct
  apply e.injective
  rw [map_add]
  change e (e.symm _) = e (e.symm _) + e (e.symm _)
  rw [e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
  funext r
  by_cases hr : r = q
  · subst r
    simp only [Pi.add_apply, ↓reduceDIte]
  · simp only [Pi.add_apply, hr, ↓reduceDIte, add_zero]

private theorem primeExponent_zero (q : Nat.Primes) [Fact q.val.Prime] : primeExponent q 0 = 0 := by
  classical
  unfold primeExponent
  apply zHatRingEquivProfiniteIntegerPrimeProduct.injective
  rw [RingEquiv.apply_symm_apply, map_zero]
  funext r
  by_cases hr : r = q
  · subst r
    simp only [↓reduceDIte, Pi.zero_apply]
  · simp only [hr, ↓reduceDIte, Pi.zero_apply]

private theorem padicPower_zero (x : G) : padicPower p x 0 = 1 :=
  (congrArg (profinitePower x) (primeExponent_zero ⟨p, Fact.out⟩)).trans
    (profinitePower_zero x)

private theorem prod_padicPowers (x : G) (a : ℕ → ℤ_[p]) (l : List ℕ) :
    (l.map fun i => padicPower p x (a i)).prod = padicPower p x (l.map a).sum := by
  induction l with
  | nil => exact (padicPower_zero p x).symm
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, ih]
    exact ((congrArg (profinitePower x) (primeExponent_add ⟨p, Fact.out⟩ (a i) (l.map a).sum)).trans
      (profinitePower_add x _ _)).symm

/-- The angle word is trivial in an abelian target with the tame torsion relation. -/
theorem angleWord_eq_one_of_tame_torsion (hp : 2 < p) (h : ℤ_[p]ˣ)
    (hh : orderOf h = p - 1) (x τ : G) (hτ : τ ^ (p - 1) = 1) :
    angleWord p h x τ = 1 := by
  let a (i : ℕ) := (↑(h⁻¹) : ℤ_[p]) ^ i
  have hprimitive : IsPrimitiveRoot (↑(h⁻¹) : ℤ_[p]) (p - 1) := by
    apply IsPrimitiveRoot.coe_units_iff.mpr
    exact IsPrimitiveRoot.iff_orderOf.mpr ((orderOf_inv h).trans hh)
  have hsum : ((List.range (p - 1)).map a).sum = 0 := by
    rw [← List.sum_toFinset a List.nodup_range, List.toFinset_range]
    exact hprimitive.geom_sum_eq_zero (by omega)
  change profinitePower ((List.range (p - 1)).map (fun i => padicPower p x (a i) * τ)).prod
    (normExponent p) = 1
  rw [List.prod_map_mul, prod_padicPowers, hsum, padicPower_zero, one_mul,
    List.map_const', List.length_range, List.prod_replicate, hτ, one_profinitePower]

/-- The abelian image of any model generator tuple satisfies `x₀ = x₁ ^ p`. -/
theorem model_wildZero_eq_wildOne_pow_in_abelian (hp : 2 < p) (h : ℤ_[p]ˣ)
    (hh : orderOf h = p - 1) (f : Model.Carrier p h →ₜ* G) :
    f (Model.generator p h .wildZero) = (f (Model.generator p h .wildOne)) ^ p := by
  let σ := f (Model.generator p h .frobenius)
  let τ := f (Model.generator p h .inertia)
  let x₀ := f (Model.generator p h .wildZero)
  let x₁ := f (Model.generator p h .wildOne)
  have ht : TamePresentation.relator p σ τ = 1 :=
    (TamePresentation.map_relator f.toMonoidHom p _ _).symm.trans
      ((congrArg f (Model.tame_relation p h)).trans (map_one f))
  have ht' := (TamePresentation.relator_eq_one_iff p σ τ).mp ht
  rw [mul_comm σ τ, mul_assoc, mul_inv_cancel, mul_one] at ht'
  have hτ : τ ^ (p - 1) = 1 := by
    apply mul_right_cancel (b := τ)
    rw [← pow_succ, one_mul, Nat.sub_add_cancel (by omega : 1 ≤ p)]
    exact ht'.symm
  have hr : wildRelator p h σ τ x₀ x₁ = 1 :=
    (map_wildRelator p f h _ _ _ _).symm.trans
      ((congrArg f (Model.wild_relation p h)).trans (map_one f))
  let y := wildAuxiliary p h σ τ x₁
  have hy : x₁ * y * x₁⁻¹ * y⁻¹ = 1 := by
    rw [mul_comm x₁ y, mul_assoc y x₁ x₁⁻¹, mul_inv_cancel, mul_one, mul_inv_cancel]
  have hs : σ * x₀ * σ⁻¹ = x₀ := by
    rw [mul_comm σ x₀, mul_assoc, mul_inv_cancel, mul_one]
  change (σ * x₀ * σ⁻¹)⁻¹ * (angleWord p h x₀ τ * x₁ ^ p * (x₁ * y * x₁⁻¹ * y⁻¹)) = 1
    at hr
  rw [angleWord_eq_one_of_tame_torsion p hp h hh x₀ τ hτ, hy, hs, one_mul, mul_one] at hr
  exact inv_mul_eq_one.mp hr

end JannsenWingberg
