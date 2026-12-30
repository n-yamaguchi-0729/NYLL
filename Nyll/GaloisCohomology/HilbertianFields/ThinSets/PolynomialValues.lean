/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.ThinSets.AffineSpace
public import Nyll.GaloisCohomology.HilbertianFields.ThinSets.Density
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Cyclic.Irreducible
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Polynomial images as thin sets

A polynomial of degree at least two with nonzero derivative has thin
image on the affine line. Over an infinite field this image is also
Zariski dense. This gives an example for the converse of Fried–Jarden,
Remark 14.5.2(b), in the affine setting.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial Set

variable {K ι : Type*} [Field K]

/-- A separable family with no rational function root cuts out a thin
locus of parameters for which a rational root exists. -/
theorem isThin_root_locus {p : Polynomial (MvPolynomial ι K)}
    (hs : (p.map (algebraMap _ (FractionRing (MvPolynomial ι K)))).Separable)
    (hn : ∀ r : FractionRing (MvPolynomial ι K), aeval r p ≠ 0) :
    IsThin {a : ι → K | ∃ b : K, eval₂ (MvPolynomial.eval a) b p = 0} := by
  refine ⟨1, {p}, one_ne_zero, ?_, fun _ h => Or.inr ⟨p, Finset.mem_singleton_self _, h⟩⟩
  intro f hf
  obtain rfl := Finset.mem_singleton.mp hf
  exact ⟨hs, hn⟩

private theorem generic_fiber_of_polynomial {f : K[X]} (hd : 1 < f.natDegree)
    (hder : derivative f ≠ 0) :
    let p := f.map MvPolynomial.C - C (MvPolynomial.X () : MvPolynomial Unit K)
    (p.map (algebraMap _ (FractionRing (MvPolynomial Unit K)))).Separable ∧
      ∀ r : FractionRing (MvPolynomial Unit K), aeval r p ≠ 0 := by
  let R := MvPolynomial Unit K
  let F := FractionRing R
  let p := f.map MvPolynomial.C - C (MvPolynomial.X () : R)
  have hs : Irreducible p := irreducible_sub_parameter f
  have hdeg : p.natDegree = f.natDegree := by
    unfold p
    rw [natDegree_sub_C, natDegree_map]
  have hi : Irreducible (p.map (algebraMap R F)) :=
    (hs.isPrimitive (hdeg.symm ▸ (Nat.zero_lt_of_lt hd).ne')
      |>.irreducible_iff_irreducible_map_fraction_map).mp hs
  refine ⟨(separable_iff_derivative_ne_zero hi).mpr ?_, fun x => ?_⟩
  · rw [derivative_map, Polynomial.map_ne_zero_iff (IsFractionRing.injective R F)]
    unfold p
    rw [derivative_sub, derivative_C, sub_zero, derivative_map]
    exact Polynomial.map_ne_zero hder
  · rw [← eval_map_algebraMap]
    apply eval_ne_zero_of_irreducible hi
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective R F), hdeg]
    exact hd.ne'

/-- Values of a nonlinear polynomial with nonzero derivative form a thin
subset of the affine line. -/
theorem isThin_polynomial_values {f : K[X]} (hd : 1 < f.natDegree)
    (hder : derivative f ≠ 0) :
    IsThin {a : Unit → K | ∃ b : K, f.eval b = a ()} := by
  obtain ⟨hs, hn⟩ := generic_fiber_of_polynomial hd hder
  apply (isThin_root_locus hs hn).mono
  rintro a ⟨b, hb⟩
  refine ⟨b, ?_⟩
  have hC : (MvPolynomial.eval a).comp MvPolynomial.C = RingHom.id K :=
    RingHom.ext fun c => MvPolynomial.eval_C c
  rw [eval₂_sub, eval₂_map, hC, eval₂_id, eval₂_C, MvPolynomial.eval_X, hb, sub_self]

/-- A single coordinate restricted to separable polynomial values suffices
to make the whole locus thin. -/
theorem isThin_coordinate_polynomial_values (i : ι) {f : K[X]} (hd : 1 < f.natDegree)
    (hder : derivative f ≠ 0) :
    IsThin {a : ι → K | ∃ b : K, f.eval b = a i} :=
  (isThin_polynomial_values hd hder).preimage_projection (fun _ => i)
    (Function.injective_of_subsingleton _)

/-- Power values are thin for any exponent at least two prime to the characteristic. -/
theorem isThin_powers (i : ι) {n : ℕ} (hn : 1 < n) (hc : (n : K) ≠ 0) :
    IsThin {a : ι → K | ∃ b : K, b ^ n = a i} := by
  have hder : derivative (X ^ n : K[X]) ≠ 0 := by
    rw [derivative_X_pow]
    exact mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ X_ne_zero)
  simpa only [eval_pow, eval_X] using
    isThin_coordinate_polynomial_values i (f := X ^ n) (by rw [natDegree_X_pow]; exact hn) hder

/-- In positive characteristic, Artin–Schreier values give another thin locus. -/
theorem isThin_artinSchreier_values (K : Type*) [Field K] (i : ι) (p : ℕ)
    [hp : Fact p.Prime] [CharP K p] :
    IsThin {a : ι → K | ∃ b : K, b ^ p - b = a i} := by
  have hd : 1 < (X ^ p - X : K[X]).natDegree := by
    rw [natDegree_X_pow_sub_X hp.out.one_lt]
    exact hp.out.one_lt
  have hder : derivative (X ^ p - X : K[X]) ≠ 0 := by
    rw [derivative_sub, derivative_X_pow, derivative_X, CharP.cast_eq_zero K p,
      map_zero, zero_mul, zero_sub]
    exact neg_ne_zero.mpr one_ne_zero
  simpa only [eval_sub, eval_pow, eval_X] using isThin_coordinate_polynomial_values i hd hder

/-- Over an infinite field the values of every nonconstant polynomial are
Zariski dense in the affine line. For the separable nonlinear polynomials
above this gives sets that are both dense and thin. -/
theorem dense_affinePoint_polynomial_values [Infinite K] {f : K[X]} (hd : 0 < f.natDegree) :
    Dense (affinePoint '' {a : Unit → K | ∃ b : K, f.eval b = a ()}) := by
  apply dense_affinePoint_of_eval_test
  intro q hq
  let e := MvPolynomial.uniqueAlgEquiv K Unit
  have hcomp : (e q).comp f = 0 := by
    apply Polynomial.zero_of_eval_zero
    intro x
    rw [eval_comp, ← eval₂_id]
    unfold e
    rw [MvPolynomial.eval₂_const_uniqueAlgEquiv]
    exact hq (fun _ => f.eval x) ⟨x, rfl⟩
  have he : e q = 0 := by
    refine (comp_eq_zero_iff.mp hcomp).resolve_right fun h => ?_
    have hdeg := congrArg natDegree h.2
    rw [natDegree_C] at hdeg
    exact hd.ne' hdeg
  exact e.injective (he.trans (map_zero e).symm)

end HilbertianFields
