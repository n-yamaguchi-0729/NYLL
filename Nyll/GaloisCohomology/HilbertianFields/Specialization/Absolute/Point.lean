/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Absolute.ExceptionalLocus
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Absolute.Irreducible
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.MonicObstruction

/-!
# Hilbert points detected by absolute equations

A new separable element at an independent tuple would give an
irreducible equation with a root in the ultrapower. A monic equation
with such a root is automatically absolutely irreducible.
-/

@[expose] public section

namespace HilbertianFields

open Filter Polynomial

variable {K I ι : Type*} [Field K] [Nonempty ι] {D : Ultrafilter I} {x : I → ι → K}

/-- It suffices to exclude roots of monic absolutely irreducible
equations. This also guarantees algebraic independence. -/
theorem isHilbertPoint_of_absolute_avoidance
    (h : ∀ p : Polynomial (MvPolynomial ι K), IsAbsoluteRootObstruction p →
      ∀ᶠ i in D.toFilter, ∀ b : K, eval₂ (MvPolynomial.eval (x i)) b p ≠ 0) :
    IsHilbertPoint K (germTuple D x) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hx : AlgebraicIndependent K (germTuple D x) := by
    apply (algebraicIndependent_germTuple_iff D x).mpr
    exact fun q hq => (h _ (isAbsoluteRootObstruction_quadratic j hq)).mono
      fun i hi => eval_ne_zero_of_avoid_scaled_quadratic j (x i) hi
  refine ⟨hx, ?_⟩
  intro b hb
  by_contra hn
  obtain ⟨p, y, hm, hd, hi, hs, he⟩ := exists_monic_root_obstruction hx hb hn
  have hp : IsAbsoluteRootObstruction p :=
    ⟨hm, hd, irreducible_map_of_germ_root (AlgebraicClosure K) hx hm hi he, hs⟩
  induction y using Germ.inductionOn with
  | _ f =>
    exact ((germ_ne_zero_iff D _).mpr ((h p hp).mono fun i hi => hi (f i)))
      ((eval₂_germTuple D x f p).symm.trans he)

/-- Characterization of Hilbert points in terms of rational root
avoidance over the original field. -/
theorem isHilbertPoint_iff_absolute_avoidance :
    IsHilbertPoint K (germTuple D x) ↔
      ∀ p : Polynomial (MvPolynomial ι K), IsAbsoluteRootObstruction p →
        ∀ᶠ i in D.toFilter, ∀ b : K, eval₂ (MvPolynomial.eval (x i)) b p ≠ 0 :=
  ⟨fun hx _ hp => (isHilbertPoint_iff_tendsto.mp hx).eventually hp.eventually,
    isHilbertPoint_of_absolute_avoidance⟩

end HilbertianFields
