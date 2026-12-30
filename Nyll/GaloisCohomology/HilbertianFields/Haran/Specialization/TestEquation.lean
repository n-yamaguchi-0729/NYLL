/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Haran.Specialization.ExceptionalLocus
public import Nyll.GaloisCohomology.HilbertianFields.Haran.Specialization.GaloisScaling

/-!
# From a generic test to a specialization test

Absorb the exceptional polynomial into the given test equation. The new
equation satisfies the same Galois condition and controls the whole family
at every point of the affine line.
-/

@[expose] public section

namespace HilbertianFields.Haran

open Polynomial

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]

/-- An absolutely irreducible Galois equation controlling a finite family
at generic parameters yields an equation of the same type controlling
that family at every ground-field parameter. -/
theorem exists_test_equation_of_generic {g : K[X][X]} (hg : IsTestEquation g)
    (hgal : IsGaloisPolynomial ((g.map (mapRingHom (algebraMap K L))).map
      (algebraMap L[X] (FractionRing L[X])))) (s : Finset K[X][X])
    (hgen : ∀ (A : Type u) [Field A] (j : L[X] →+* A), Function.Injective j →
      Irreducible (g.map (j.comp (mapRingHom (algebraMap K L)))) →
      ∀ f ∈ s, Irreducible (f.map (j.comp (mapRingHom (algebraMap K L))))) :
    ∃ p : K[X][X], IsTestEquation p ∧
      IsGaloisPolynomial ((p.map (mapRingHom (algebraMap K L))).map
        (algebraMap L[X] (FractionRing L[X]))) ∧
      ∀ a : K, Irreducible (p.map ((algebraMap K L).comp (evalRingHom a))) →
        ∀ f ∈ s, Irreducible (f.map (evalRingHom a)) := by
  obtain ⟨q, hq, he⟩ := exists_exceptional_polynomial g (lt_of_lt_of_le (by decide) hg.degree)
    s hgen
  refine ⟨g.scaleRoots q, hg.scaleRoots hq, isGaloisPolynomial_scaleRoots_map hg.monic hgal hq, ?_⟩
  intro a hi
  obtain ⟨ha, hi'⟩ := (hg.irreducible_scaleRoots_specialization_iff L q a).mp hi
  exact he a ha hi'

end HilbertianFields.Haran
