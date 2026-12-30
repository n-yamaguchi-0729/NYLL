/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Single.Subextension
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Transfer along an integral primitive element

A prescribed monic irreducible equation for a primitive element tests
irreducibility of any other monic irreducible polynomial having a root
in its extension. Here the coefficients lie in an integrally closed
domain, and the test works after any embedding of that domain in a field.
-/

@[expose] public section

namespace HilbertianFields.Haran

open IntermediateField Polynomial

/-- If the simple extension cut out by `g` contains a root of `p`, its
degree bounds that of `p`, and irreducibility of `g` after extending
coefficients forces irreducibility of `p` there. -/
theorem generic_test_of_primitive_root {R F M : Type*}
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [Field F] [Algebra R F] [IsFractionRing R F]
    [Field M] [Algebra F M] [FiniteDimensional F M]
    {g p : R[X]} (hm : g.Monic) (hi : Irreducible g)
    {y : M} (hy : F⟮y⟯ = ⊤) (hg : aeval y (g.map (algebraMap R F)) = 0)
    (hp : p.Monic) (hip : Irreducible p)
    {w : M} (hw : aeval w (p.map (algebraMap R F)) = 0) :
    p.natDegree ≤ g.natDegree ∧
      ∀ (A : Type*) [Field A] (j : R →+* A), Function.Injective j →
        Irreducible (g.map j) → Irreducible (p.map j) := by
  let i := algebraMap R F
  have hig : Irreducible (g.map i) := hm.irreducible_iff_irreducible_map_fraction_map.mp hi
  have hip' : Irreducible (p.map i) := hp.irreducible_iff_irreducible_map_fraction_map.mp hip
  have he := minpoly.eq_of_irreducible_of_monic hig hg (hm.map i)
  refine ⟨?_, ?_⟩
  · have hw' := minpoly.eq_of_irreducible_of_monic hip' hw (hp.map i)
    rw [← hp.natDegree_map i, ← hm.natDegree_map i, he, hw',
      (Field.primitive_element_iff_minpoly_natDegree_eq F y).mp hy]
    exact minpoly.natDegree_le w
  intro A _ j hj hjg
  let : Algebra F A := (IsFractionRing.lift (K := F) hj).toAlgebra
  have hj' : (algebraMap F A).comp i = j :=
    RingHom.ext fun r ↦ IsFractionRing.lift_algebraMap (K := F) hj r
  have hmin : Irreducible ((minpoly F y).map (algebraMap F A)) := by
    rw [← he, Polynomial.map_map, hj']
    exact hjg
  rw [← hj', ← Polynomial.map_map]
  exact irreducible_map_of_primitive A hy hmin hip' hw

end HilbertianFields.Haran
