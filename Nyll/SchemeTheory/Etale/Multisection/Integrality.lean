/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Etale.Multisection.Cancellation
public import Nyll.SchemeTheory.Etale.Multisection.Denominators
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# Integrality after changing the parameter

We change the parameter `t` on the affine line to `y = t - (x^N / u)^p`,
where `x = f(t)` for a monic polynomial of positive degree. The degree
estimate first gives integrality of `x`. Then two applications of the
geometric sum identity give integral inverses for the two denominators.
-/

@[expose] public section

open Polynomial

namespace Algebra.EtaleMultisection

variable {R B A C : Type*} [CommRing R] [CommRing B] [CommRing A] [CommRing C]
variable [Algebra R B] [Algebra R[X] B] [IsScalarTower R R[X] B]
variable [Algebra A C] [Algebra R A] [Algebra R C] [IsScalarTower R A C]

private lemma isIntegral_parameter (φ : B →ₐ[R] C) {f : R[X]} (hf : f.Monic)
    (hd : 0 < f.natDegree) (h : IsIntegral A (φ (algebraMap R[X] B f))) :
    IsIntegral A (φ (algebraMap R[X] B X)) := by
  cases subsingleton_or_nontrivial A with
  | inl hA =>
    have := Module.subsingleton A C
    rw [Subsingleton.elim (φ _) 0]
    exact isIntegral_zero
  | inr hA =>
    apply IsIntegral.of_aeval_monic (hf.map (algebraMap R A))
      (by rwa [hf.natDegree_map, ← Nat.pos_iff_ne_zero])
    rw [aeval_map_algebraMap, aeval_algHom_apply, aeval_algebraMap_apply, aeval_X_left_apply]
    exact h

private lemma isIntegral_map (φ : B →ₐ[R] C) {f : R[X]} (hf : f.Monic)
    (hd : 0 < f.natDegree) (h : IsIntegral A (φ (algebraMap R[X] B f)))
    {z : B} (hz : IsIntegral R[X] z) : IsIntegral A (φ z) := by
  let E := integralClosure A C
  let t : E := ⟨_, isIntegral_parameter φ hf hd h⟩
  let i := eval₂RingHom ((algebraMap A E).comp (algebraMap R A)) t
  apply isIntegral_trans (A := E)
  refine IsIntegral.map_of_comp_eq i φ.toRingHom ?_ hz
  apply Polynomial.ringHom_ext
  · intro a
    change (algebraMap E C) (eval₂ _ t (Polynomial.C a)) =
      φ (algebraMap R[X] B (Polynomial.C a))
    rw [eval₂_C, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply,
      ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply R R[X] B, φ.commutes,
      IsScalarTower.algebraMap_apply R A C]
  · change (algebraMap E C) (eval₂ _ t X) = φ (algebraMap R[X] B X)
    rw [eval₂_X]
    rfl

private lemma exists_integral_inverse {b c q : C} {m : ℕ}
    (hb : IsIntegral A b) (hc : IsIntegral A c) (hq : IsIntegral A q)
    (h : (1 - b * c) ^ m = b * q) :
    ∃ v : C, IsIntegral A v ∧ b * v = 1 := by
  let z : integralClosure A C := ⟨1 - b * c, isIntegral_one.sub (hb.mul hc)⟩
  obtain ⟨s, hs⟩ := one_sub_dvd_one_sub_pow z m
  have hs' : 1 - (1 - b * c) ^ m = (1 - (1 - b * c)) * (s : C) :=
    congrArg (integralClosure A C).val hs
  refine ⟨q + c * s, hq.add (hc.mul s.property), ?_⟩
  rw [h, sub_sub_cancel] at hs'
  rw [mul_add, ← mul_assoc, ← hs', add_sub_cancel]

private lemma integral_of_clear {b z v : C} {n : ℕ} (hv : IsIntegral A v)
    (he : b * v = 1) (hz : IsIntegral A (z * b ^ n)) : IsIntegral A z := by
  have h := hz.mul (hv.pow n)
  rwa [mul_assoc, ← mul_pow, he, one_pow, mul_one] at h

section

omit [Algebra R[X] B] [IsScalarTower R R[X] B] [Algebra R A] [IsScalarTower R A C]

private lemma integral_image (φ : B →ₐ[R] C) {x b r c t : B} {k N p : ℕ} (hp : 0 < p)
    (hk : 0 < k) (hc : 1 - b ^ k = x * c) (ht : IsIntegral A (φ t))
    (hb : IsIntegral A (φ b)) (hrc : IsIntegral A (φ (r * c ^ N)))
    (hden : ∀ z : B, ∃ m : ℕ, IsIntegral A (φ (b ^ m * z)))
    (y : A) (he : φ x ^ (N * p) = (φ t - algebraMap A C y) * φ (b * r) ^ p) :
    ∀ z : B, IsIntegral A (φ z) := by
  let q := (φ t - algebraMap A C y) * φ b ^ (p - 1) * φ (r * c ^ N) ^ p
  have hq : IsIntegral A q :=
    ((ht.sub isIntegral_algebraMap).mul (hb.pow _)).mul (hrc.pow _)
  have he' : (1 - φ b * φ b ^ (k - 1)) ^ (N * p) = φ b * q := by
    rw [← pow_succ', Nat.sub_add_cancel hk, ← map_pow, ← map_one φ, ← map_sub, hc,
      map_mul, mul_pow, he]
    dsimp [q]
    rw [map_mul, map_mul, map_pow, pow_mul (φ c), mul_pow, mul_pow,
      ← mul_assoc (φ b), mul_left_comm (φ b), ← pow_succ', Nat.sub_add_cancel hp]
    ring
  obtain ⟨v, hv, heq⟩ := exists_integral_inverse hb (hb.pow _) hq he'
  intro z
  obtain ⟨n, hn⟩ := hden z
  rw [map_mul, map_pow, mul_comm] at hn
  exact integral_of_clear hv heq hn

private lemma integral_localization (φ : B →ₐ[R] C) {x u t : B} {N p : ℕ} (hp : 0 < p)
    (hu : x ∣ 1 - u) (hφ : ∀ z : B, IsIntegral A (φ z))
    (hfrac : ∀ z : C, ∃ (m : ℕ) (a : B), z * φ u ^ m = φ a)
    (y : A) (he : φ x ^ (N * p) = (φ t - algebraMap A C y) * φ u ^ p) :
    Algebra.IsIntegral A C := by
  obtain ⟨a, ha⟩ := hu
  let q := (φ t - algebraMap A C y) * φ u ^ (p - 1) * φ a ^ (N * p)
  have hq : IsIntegral A q :=
    (((hφ t).sub isIntegral_algebraMap).mul ((hφ u).pow _)).mul ((hφ a).pow _)
  have he' : (1 - φ u * 1) ^ (N * p) = φ u * q := by
    rw [mul_one, ← map_one φ, ← map_sub, ha, map_mul, mul_pow, he]
    dsimp [q]
    rw [← mul_assoc (φ u), mul_left_comm (φ u), ← pow_succ', Nat.sub_add_cancel hp]
  obtain ⟨v, hv, heq⟩ := exists_integral_inverse (hφ u) isIntegral_one hq he'
  refine ⟨fun z ↦ ?_⟩
  obtain ⟨n, a', hn⟩ := hfrac z
  exact integral_of_clear (n := n) hv heq (by rw [hn]; exact hφ a')

end

open scoped Pointwise

variable [IsNoetherianRing R]

private lemma integral_aeval_of_equation (φ : B →ₐ[R] C)
    {f : R[X]} (hf : f.Monic) (hd : 0 < f.natDegree)
    {b r c : B} {k n d p : ℕ} (hp : 0 < p) (hk : 0 < k)
    (hc : 1 - b ^ k = algebraMap R[X] B f * c)
    (hbi : IsIntegral R[X] b) (hrc : IsIntegral R[X] (r * c ^ (n + (3 * d + 3))))
    (hden : ∀ z : B, ∃ m : ℕ, IsIntegral R[X] (b ^ m * z))
    {V : Submodule R B} (hV : V.FG) (h1 : (1 : B) ∈ V)
    (hm : V * V ≤ piece (algebraMap R[X] B f) V d)
    (ht : algebraMap R[X] B X ∈ V) (hb : b ∈ V)
    (hr : r ∈ piece (algebraMap R[X] B f) V n)
    (hu : algebraMap R[X] B f ∣ 1 - b * r)
    (hfrac : ∀ z : C, ∃ (m : ℕ) (a : B), z * φ (b * r) ^ m = φ a)
    (y : C) (he : φ (algebraMap R[X] B f) ^ ((n + (3 * d + 3)) * p) =
      (φ (algebraMap R[X] B X) - y) * φ (b * r) ^ p) :
    (aeval (R := R) y).toRingHom.IsIntegral := by
  let ψ := aeval (R := R) y
  let := ψ.toRingHom.toAlgebra
  have : IsScalarTower R R[X] C := IsScalarTower.of_algebraMap_eq fun a ↦ (ψ.commutes a).symm
  have hy : algebraMap R[X] C X = y := aeval_X y
  rw [← hy] at he
  have hx := isIntegral_of_perturbation φ X hV h1 hm ht hb hr hp he
  have hφ := integral_image φ hp hk hc (isIntegral_parameter φ hf hd hx)
    (isIntegral_map φ hf hd hx hbi) (isIntegral_map φ hf hd hx hrc)
    (fun z ↦ (hden z).imp fun _ hm ↦ isIntegral_map φ hf hd hx hm) X he
  exact algebraMap_isIntegral_iff.mpr (integral_localization φ hp hu hφ hfrac X he)

/-- On a principal open containing the finite fibre `f = 0` we can modify
the coordinate by a `p`th power to make the structure map integral. -/
theorem exists_integral_parameter [FiniteType R[X] B] [QuasiFinite R[X] B]
    {D : Type*} [CommRing D] [Algebra R[X] D] [Algebra.IsIntegral R[X] D]
    (ε : B →ₐ[R[X]] D) {f : R[X]} (hf : f.Monic) (hd : 0 < f.natDegree)
    (hker : RingHom.ker ε.toRingHom = Ideal.span {algebraMap R[X] B f}) {p : ℕ} (hp : 0 < p) :
    ∃ u : B, ε u = 1 ∧ ∃ v : Localization.Away u,
      (aeval (R := R) (algebraMap B (Localization.Away u) (algebraMap R[X] B X) -
        v ^ p)).toRingHom.IsIntegral := by
  let t := algebraMap R[X] B X
  let x := algebraMap R[X] B f
  let S := (integralClosure R[X] B).restrictScalars R
  obtain ⟨b, hbi, hb1, hden⟩ := exists_denominator ε hker
  obtain ⟨k, c, hk, hc, hbc⟩ := exists_power_denominator hbi hb1 hden
  have hx : x ∈ S := isIntegral_algebraMap
  have ht : t ∈ S := isIntegral_algebraMap
  have hxi : IsIntegral (adjoin R {x}) ((AlgHom.id R B) (algebraMap R[X] B f)) := by
    let a : adjoin R {x} := ⟨x, subset_adjoin (Set.mem_singleton _)⟩
    exact isIntegral_algebraMap (x := a)
  obtain ⟨V, d, hV, h1, htV, hbV, hle, hm⟩ := exists_generators hx ht (show b ∈ S from hbi)
    (isIntegral_parameter _ hf hd hxi) (isIntegral_map _ hf hd hxi hbi)
  obtain ⟨n, r, hr, hr1, hrc⟩ := exists_low_degree_numerator h1 hbV hm hx hle hV hc
    hbc (show 0 < 3 * d + 3 by omega)
  let u := b * r
  have hu : x ∣ 1 - u := by
    rw [show 1 - u = 1 - b + b * (1 - r) by dsimp [u]; ring]
    exact dvd_add hb1 (dvd_mul_of_dvd_right hr1 b)
  let F := Localization.Away u
  let φ := IsScalarTower.toAlgHom R B F
  let v := φ x ^ (n + (3 * d + 3)) * IsLocalization.Away.invSelf (S := F) u
  refine ⟨u, ?_, v, ?_⟩
  · have h : 1 - u ∈ RingHom.ker ε.toRingHom := by
      rw [hker, Ideal.mem_span_singleton]
      exact hu
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at h
    exact h.symm
  · refine integral_aeval_of_equation φ hf hd hp hk hc hbi hrc hden hV h1 hm htV hbV hr hu
      (IsLocalization.Away.surj u) (φ t - v ^ p) ?_
    have hv : v * φ u = φ x ^ (n + (3 * d + 3)) := by
      dsimp [v, φ]
      rw [mul_assoc, mul_comm (IsLocalization.Away.invSelf _),
        IsLocalization.Away.mul_invSelf, mul_one]
    rw [sub_sub_cancel, ← mul_pow, pow_mul]
    exact congrArg (· ^ p) hv.symm

end Algebra.EtaleMultisection
