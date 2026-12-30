/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.ThinSets.PolynomialValues
public import Nyll.GaloisCohomology.HilbertianFields.ThinSets.IntegralParameters
public import Nyll.GaloisCohomology.HilbertianFields.FunctionFields.FiniteType

/-!
# Integral points outside polynomial images

Finitely many nonlinear polynomial maps with nonzero derivatives
simultaneously omit infinitely many integral values whenever the
coefficient field is Hilbertian over the chosen parameter ring.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial Set

/-- Integral specialization outside finitely many polynomial images.
Each of the maps is allowed to take inputs from the entire field. -/
theorem IsHilbertianOver.infinite_avoiding_polynomial_values
    {R K : Type*} [CommRing R] [Field K] [Algebra R K] (h : IsHilbertianOver R K)
    (s : Finset K[X]) (hs : ∀ f ∈ s, 1 < f.natDegree ∧ derivative f ≠ 0) :
    {a : R | ∀ f ∈ s, ∀ b : K, f.eval b ≠ algebraMap R K a}.Infinite := by
  let T (f : K[X]) := {a : Unit → K | ∃ b : K, f.eval b = a ()}
  have ht : IsThin (⋃ f ∈ (s : Set K[X]), T f) :=
    (isThin_biUnion_iff s.finite_toSet).mpr fun f hf =>
      isThin_polynomial_values (hs f hf).1 (hs f hf).2
  have hi : Function.Injective (fun a : Unit → R => a ()) := by
    intro a b he
    funext u
    cases u
    exact he
  refine ((h.infinite_avoiding_thin ht).image hi.injOn).mono ?_
  rintro _ ⟨a, ha, rfl⟩ f hf b hb
  exact ha (mem_iUnion₂.mpr ⟨f, hf, b, hb⟩)

/-- Infinitely many integers lie outside the union of the rational images
of a finite family of nonlinear polynomials over the rationals. -/
theorem infinite_int_avoiding_polynomial_values_rat (s : Finset ℚ[X])
    (hs : ∀ f ∈ s, 1 < f.natDegree) :
    {a : ℤ | ∀ f ∈ s, ∀ b : ℚ, f.eval b ≠ a}.Infinite :=
  isHilbertianOver_int_rat.infinite_avoiding_polynomial_values s fun f hf =>
    ⟨hs f hf, derivative_ne_zero.mpr (Nat.zero_lt_of_lt (hs f hf)).ne'⟩

end HilbertianFields
