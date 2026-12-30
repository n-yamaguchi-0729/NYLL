/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Absolute.MonicProjection
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Projections
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.RootTest

/-!
# Descent of a monic equation for a germ

Suppose a tuple and a proposed root both live in the ground-field
ultrapower. An equation over the larger constants for their images
projects to a monic equation of the same degree over the ground field.
-/

@[expose] public section

namespace HilbertianFields

open Filter Polynomial

variable {ι I K L : Type*} [Field K] [Field L] [Algebra K L]
  {D : Ultrafilter I} {x : ι → Germ D.toFilter K} {b : Germ D.toFilter K}

/-- Project a monic equation for a ground-field germ from an arbitrary
extension of the constants. -/
theorem exists_monic_equation_of_germMap_root {q : Polynomial (MvPolynomial ι L)}
    (hq : q.Monic) (hb : eval₂ (MvPolynomial.aeval (germMap (E := L) D ∘ x)).toRingHom
      (germMap (E := L) D b) q = 0) :
    ∃ p : Polynomial (MvPolynomial ι K), p.Monic ∧ p.natDegree = q.natDegree ∧
      eval₂ (MvPolynomial.aeval x).toRingHom b p = 0 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : L) ≠ 0)
  obtain ⟨p, hp, hd, he⟩ := exists_monic_projection φ hφ hq
  refine ⟨p, hp, hd, ?_⟩
  obtain ⟨y, rfl⟩ := germTuple_surjective D x
  induction b using Germ.inductionOn with
  | _ z =>
    change eval₂ (MvPolynomial.aeval
      (germTuple D (fun j ↦ algebraMap K L ∘ y j))).toRingHom
      (Germ.coeRingHom D.toFilter (algebraMap K L ∘ z)) q = 0 at hb
    rw [eval₂_germTuple] at hb
    refine (eval₂_germTuple D y z p).trans ?_
    apply Germ.coe_eq.mpr
    have hv : ∀ᶠ j in D.toFilter,
        eval₂ (MvPolynomial.eval (algebraMap K L ∘ y j)) (algebraMap K L (z j)) q = 0 :=
      Germ.coe_eq.mp hb
    filter_upwards [hv] with j hj
    exact (he (y j) (z j)).trans ((congrArg φ hj).trans (map_zero φ))

/-- Every equation at a ground-field germ also holds after extending
the constants and mapping the tuple and root to the larger ultrapower. -/
theorem eval₂_germMap_map (L : Type*) [Field L] [Algebra K L]
    (p : Polynomial (MvPolynomial ι K)) (x : ι → Germ D.toFilter K)
    (b : Germ D.toFilter K) :
    eval₂ (MvPolynomial.aeval (germMap (E := L) D ∘ x)).toRingHom
      (germMap (E := L) D b) (p.map (MvPolynomial.map (algebraMap K L))) =
      germMap (E := L) D (eval₂ (MvPolynomial.aeval x).toRingHom b p) := by
  let j := germMap (K := K) (E := L) D
  have he : (MvPolynomial.aeval (j ∘ x) (R := L)).toRingHom.comp
      (MvPolynomial.map (algebraMap K L)) =
      j.toRingHom.comp (MvPolynomial.aeval x).toRingHom := by
    apply RingHom.ext
    intro q
    exact (MvPolynomial.aeval_map_algebraMap L (j ∘ x) q).trans
      (MvPolynomial.comp_aeval_apply x j q).symm
  rw [eval₂_map, he]
  exact (Polynomial.hom_eval₂ p _ j.toRingHom b).symm

end HilbertianFields
