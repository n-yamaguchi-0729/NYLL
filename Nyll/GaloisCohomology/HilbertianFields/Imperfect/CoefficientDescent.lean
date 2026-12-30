/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Projections

/-!
# Descending polynomial coefficients from an ultrapower

At an independent tuple of germs from a subfield, a polynomial has
value in the smaller ultrapower only when all its coefficients descend.
We apply this to the subfield of Frobenius powers.
-/

@[expose] public section

namespace HilbertianFields.Imperfect

open Filter MvPolynomial

variable {K F ι I : Type*} [Field K] [Field F] {D : Ultrafilter I}

/-- Recover a polynomial over the ground field by projecting its
coefficients along a linear retraction. -/
theorem exists_map_of_aeval_germMap [Algebra F K] {x : ι → Germ D.toFilter F}
    (hx : AlgebraicIndependent K (germMap (E := K) D ∘ x))
    {P : MvPolynomial ι K} {v : Germ D.toFilter F}
    (hP : aeval (germMap (E := K) D ∘ x) P = germMap D v) :
    ∃ Q : MvPolynomial ι F, P = map (algebraMap F K) Q := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : K) ≠ 0)
  have hφ' (t : F) : φ (algebraMap F K t) = t := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hφ, smul_eq_mul, mul_one]
  obtain ⟨Q, hQ⟩ := RationalDescent.exists_coordinate φ P
  refine ⟨Q, (algebraicIndependent_iff_injective_aeval.mp hx) ?_⟩
  obtain ⟨t, rfl⟩ := germTuple_surjective D x
  rw [germMap_tuple, aeval_germTuple] at hP
  rw [germMap_tuple, aeval_germTuple, aeval_germTuple]
  induction v using Germ.inductionOn with
  | _ f =>
    have he : ∀ᶠ j in D.toFilter, eval (algebraMap F K ∘ t j) P =
        algebraMap F K (f j) := Germ.coe_eq.mp hP
    apply Germ.coe_eq.mpr
    filter_upwards [he] with j hj
    rw [RationalDescent.eval_ground, hQ, hj, hφ']

/-- A polynomial taking a Frobenius power value at an independent
tuple of Frobenius powers has all coefficients in the Frobenius image. -/
theorem exists_map_of_aeval_pow (p : ℕ) [ExpChar K p]
    {x : ι → Germ D.toFilter K} (hx : AlgebraicIndependent K (x ^ p))
    {P : MvPolynomial ι K} {v : Germ D.toFilter K} (hP : aeval (x ^ p) P = v ^ p) :
    ∃ Q : MvPolynomial ι (frobenius K p).fieldRange,
      P = map (algebraMap (frobenius K p).fieldRange K) Q := by
  let F := (frobenius K p).fieldRange
  have h (z : Germ D.toFilter K) : ∃ w : Germ D.toFilter F, z ^ p = germMap D w := by
    induction z using Germ.inductionOn with
    | _ f =>
      refine ⟨Germ.coeRingHom D.toFilter fun i ↦ ⟨f i ^ p, f i, rfl⟩, ?_⟩
      change (Germ.coeRingHom D.toFilter f) ^ p = _
      rw [← map_pow]
      rfl
  choose w hw using h
  have hx' : x ^ p = germMap D ∘ (w ∘ x) := funext fun i ↦ hw (x i)
  rw [hx'] at hx
  rw [hx', hw] at hP
  exact exists_map_of_aeval_germMap hx hP

end HilbertianFields.Imperfect
