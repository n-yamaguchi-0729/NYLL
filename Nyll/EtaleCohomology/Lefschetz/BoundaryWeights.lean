/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Frobenius.DisjointWeights
public import Nyll.EtaleCohomology.Lefschetz.BoundaryDuality
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Removing a possibly singular boundary by weights

In a pencil on a variety of dimension `m + 1`, the middle cohomology
of a smooth member has weight `m`. The boundary has weights at most
`m + 1`, so its dual twisted by the top degree has weights at least
`m + 1`. Work with the forward maps on both open schemes.
-/

public section

open Polynomial Stacks.EtaleCohomology

namespace EtaleCohomology.Lefschetz

variable {K V A T : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup A] [Module K A] [AddCommGroup T] [Module K T]

private theorem aeval_map_of_intertwining (F : Module.End K V) (G : Module.End K T)
    (r : V →ₗ[K] T) (hr : ∀ y, r (F y) = G (r y)) (p : K[X]) (x : V) :
    aeval G p (r x) = r (aeval F p x) := by
  induction p using Polynomial.induction_on generalizing x with
  | C a => simp only [aeval_C, Module.algebraMap_end_apply, map_smul]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul (aeval G), map_mul (aeval F),
      aeval_X, aeval_X, mul_apply_eq_comp, mul_apply_eq_comp, ← hr, ih]

variable [FiniteDimensional K V]

/-- A mixed characteristic polynomial excludes the eigenvalue zero,
even for an embedding which is not assumed continuous. -/
theorem bijective_of_mixed_weights {q : ℕ} (hq : 0 < q) {ι : K →+* ℂ} {w : ℤ}
    (F : Module.End K V) (hF : IsCharpolyMixedOfWeightLE q ι w F) :
    Function.Bijective F := by
  suffices h : Function.Injective F from ⟨h, LinearMap.injective_iff_surjective.mp h⟩
  by_contra hinj
  have he : F.HasEigenvalue 0 := by
    rwa [Module.End.hasEigenvalue_iff, Module.End.eigenspace_zero, ne_eq, LinearMap.ker_eq_bot]
  have hz := (Module.End.hasEigenvalue_iff_isRoot_charpoly F 0).mp he
  obtain ⟨_, _, hw⟩ := hF _ (Polynomial.IsRoot.map ι hz)
  exact hw.ne_zero hq (map_zero ι)

private theorem root_twistedInverse_dualMap {q : ℕ} (hq : 1 < q) (ι : K →+* ℂ)
    (F : V ≃ₗ[K] V) (d : ℕ) {z : ℂ}
    (hz : ((twistedInverse ((q : K) ^ d) F).dualMap.charpoly.map ι).IsRoot z) :
    (F.toLinearMap.charpoly.map ι).IsRoot ((q : ℂ) ^ d / z) := by
  let B : Module.Dual K V →ₗ[K] V →ₗ[K] K := LinearMap.id
  have : B.IsPerfPair := LinearMap.IsPerfPair.of_bijective B Function.bijective_id
  let D := (twistedInverse ((q : K) ^ d) F).dualMap
  have he (f : Module.Dual K V) (v : V) : B (D f) (F.toLinearMap v) = (q : K) ^ d * B f v := by
    change f ((q : K) ^ d • F.symm (F v)) = _ * f v
    rw [LinearEquiv.symm_apply_apply, map_smul, smul_eq_mul]
  have hq' : 0 < q := Nat.lt_trans Nat.zero_lt_one hq
  have hc : (q : ℂ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hq'.ne')
  have hk : (q : K) ^ d ≠ 0 := by
    intro h
    apply hc
    simpa only [map_pow, map_natCast, map_zero] using congrArg ι h
  have hr := (isRoot_div_charpoly_of_isPerfPair (B := B) (f := D)
    (g := F.toLinearMap) he hk ι hz).2
  rwa [map_pow, map_natCast] at hr

/-- Purity of the twisted contragredient over the coefficient field. -/
theorem pure_twistedInverse_dualMap {q : ℕ} (hq : 1 < q) {ι : K →+* ℂ} {w : ℤ}
    (F : V ≃ₗ[K] V) (hF : IsCharpolyPureOfWeight q ι w F.toLinearMap) (d : ℕ) :
    IsCharpolyPureOfWeight q ι (2 * (d : ℤ) - w)
      (twistedInverse ((q : K) ^ d) F).dualMap := by
  intro z hz
  have hq' : 0 < q := Nat.lt_trans Nat.zero_lt_one hq
  have hc : (q : ℂ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hq'.ne')
  have h := (hF _ (root_twistedInverse_dualMap hq ι F d hz)).zpow_div hq' (d : ℤ)
  rwa [zpow_natCast, div_div_cancel₀ hc] at h

variable {U B C : Type*} [AddCommGroup U] [Module K U]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup C] [Module K C]

private theorem coprime_of_twisted_boundary {q : ℕ} (hq : 1 < q) {ι : K →+* ℂ}
    (m : ℕ) (H : Module.End K V) (G : B ≃ₗ[K] B)
    (hH : IsCharpolyPureOfWeight q ι m H)
    (hG : IsCharpolyMixedOfWeightLE q ι ((m : ℤ) + 1) G.toLinearMap) :
    IsCoprime H.charpoly (twistedInverse ((q : K) ^ (m + 1)) G).dualMap.charpoly := by
  classical
  rw [← Polynomial.isCoprime_map ι, ← EuclideanDomain.gcd_isUnit_iff,
    Polynomial.isUnit_iff_degree_eq_zero]
  by_contra h
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ h
  obtain ⟨hv, hd⟩ := Polynomial.isRoot_gcd_iff_isRoot_left_right.mp hz
  obtain ⟨w, hw, ha⟩ := hG _ (root_twistedInverse_dualMap hq ι G (m + 1) hd)
  have hb := (hH z hv).zpow_div (Nat.lt_trans Nat.zero_lt_one hq) ((m + 1 : ℕ) : ℤ)
  rw [zpow_natCast] at hb
  have := ha.weight_unique hb hq
  omega

/-- Extract the two annihilating polynomials used in the open-pencil argument.
Here `t` restricts to the open ambient scheme, `j` restricts the smooth member,
and `s` restricts the open ambient scheme to the punctured member. -/
theorem exists_coprime_boundary_polynomials
    {q : ℕ} (hq : 1 < q) {ι : K →+* ℂ} (m : ℕ)
    (Q : A →ₗ[K] B →ₗ[K] C) (t : U →ₗ[K] A)
    (ht : ∀ x, x ∈ LinearMap.range t ↔ ∀ b, Q x b = 0)
    (F : Module.End K A) (G : Module.End K B)
    (h : ∀ x b, Q (F x) (G b) = (q : K) ^ (m + 1) • Q x b)
    (hG : IsCharpolyMixedOfWeightLE q ι ((m : ℤ) + 1) G)
    (H : Module.End K V) (hH : IsCharpolyPureOfWeight q ι m H)
    (L : Module.End K T) (j : V →ₗ[K] T) (s : A →ₗ[K] T)
    (hj : ∀ y, j (H y) = L (j y)) (hs : ∀ x, s (F x) = L (s x)) :
    ∃ p r : K[X], IsCoprime p r ∧
      LinearMap.range (s.comp t) ≤ (LinearMap.range (s.comp t)).comap L ∧
      (∀ y, aeval L p (j y) = 0) ∧
      ∀ x, aeval L r (s x) ∈ LinearMap.range (s.comp t) := by
  let c := (q : K) ^ (m + 1)
  let g := LinearEquiv.ofBijective G (bijective_of_mixed_weights
    (Nat.lt_trans Nat.zero_lt_one hq) G hG)
  let r := (twistedInverse c g).dualMap.charpoly
  obtain ⟨hst, hr⟩ := boundary_charpoly_image Q t ht F g c h
  refine ⟨H.charpoly, r, coprime_of_twisted_boundary hq m H g hH hG, ?_, ?_, ?_⟩
  · rintro _ ⟨u, rfl⟩
    obtain ⟨z, hz⟩ := hst (t u) ⟨u, rfl⟩
    exact ⟨z, (congrArg s hz).trans (hs (t u))⟩
  · intro y
    rw [aeval_map_of_intertwining H L j hj, H.aeval_self_charpoly,
      LinearMap.zero_apply, map_zero]
  · intro x
    obtain ⟨u, hu⟩ := hr x
    exact ⟨u, (congrArg s hu).trans (aeval_map_of_intertwining F L s hs r x).symm⟩

end EtaleCohomology.Lefschetz
