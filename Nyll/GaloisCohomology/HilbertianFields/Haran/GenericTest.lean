/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Haran.RegularGenerator
public import Nyll.GaloisCohomology.HilbertianFields.Haran.Product
public import Nyll.GaloisCohomology.HilbertianFields.Haran.Transfer.Splitting
public import Nyll.GaloisCohomology.HilbertianFields.Haran.GaloisPolynomial.RootCriterion

/-!
# Testing a finite family using its common splitting field

The generator over the enlarged constant field simultaneously controls
all the degrees. Absolute irreducibility keeps each member irreducible
over that field before specialization.
-/

@[expose] public section

namespace HilbertianFields.Haran

open Polynomial IntermediateField

universe u

variable {K L E : Type*} [Field K] [Field L] [Field E] [Algebra K L] [Algebra K E]
  [Algebra L E] [IsScalarTower K L E]

/-- Each equation in the family splits over the indicated extension,
including after rewriting with the enlarged constant field. -/
theorem splits_of_product {x z : E} {s : Finset K[X][X]}
    (hs : ∀ p ∈ s, IsTestEquation p)
    (hsplit : IsSplittingField L⟮x⟯ L⟮x⟯⟮z⟯
      ((∏ p ∈ s, p).map (aeval (⟨x, mem_adjoin_simple_self L x⟩ : L⟮x⟯) :
        K[X] →ₐ[K] L⟮x⟯).toRingHom)) {p : K[X][X]} (hp : p ∈ s) :
    ((p.map (mapRingHom (algebraMap K L))).map ((algebraMap L⟮x⟯ L⟮x⟯⟮z⟯).comp
      (aeval (⟨x, mem_adjoin_simple_self L x⟩ : L⟮x⟯) : L[X] →ₐ[L] L⟮x⟯).toRingHom)).Splits := by
  let i := (aeval (⟨x, mem_adjoin_simple_self L x⟩ : L⟮x⟯) : K[X] →ₐ[K] L⟮x⟯).toRingHom
  have he := IsSplittingField.splits L⟮x⟯⟮z⟯ ((∏ p ∈ s, p).map i)
  rw [Polynomial.map_map, RingHom.comp_assoc, aeval_comp_mapRingHom, ← Polynomial.map_map]
  apply he.of_dvd
  · exact (((monic_prod_of_monic s id fun f hf => (hs f hf).monic).map i).map _).ne_zero
  · exact Polynomial.map_dvd _ (Polynomial.map_dvd _ (Finset.dvd_prod_of_mem id hp))

/-- The derivative condition for the original equation follows from
generic Galoisness over the extended constants. -/
theorem derivative_ne_zero_of_galois {p : K[X][X]}
    (h : IsGaloisPolynomial ((p.map (mapRingHom (algebraMap K L))).map
      (algebraMap L[X] (FractionRing L[X])))) : derivative p ≠ 0 := by
  have hd := (separable_iff_derivative_ne_zero h.1).mp h.2.1
  rw [derivative_map, derivative_map] at hd
  intro he
  exact hd (by rw [he, Polynomial.map_zero, Polynomial.map_zero])

/-- A generic Galois equation detecting a nonempty finite family of
absolute equations over an enlarged field of constants. -/
theorem exists_generic_test [FiniteDimensional K L] [IsGalois K L]
    {s : Finset K[X][X]} (hne : s.Nonempty) (hs : ∀ p ∈ s, IsTestEquation p)
    (a : K) (h : ((∏ p ∈ s, p).map (parameterMap a L)).Splits) :
    ∃ g : K[X][X], IsTestEquation g ∧
      IsGaloisPolynomial ((g.map (mapRingHom (algebraMap K L))).map
        (algebraMap L[X] (FractionRing L[X]))) ∧
      ∀ (A : Type u) [Field A] (j : L[X] →+* A), Function.Injective j →
        Irreducible (g.map (j.comp (mapRingHom (algebraMap K L)))) →
        ∀ f ∈ s, Irreducible (f.map (j.comp (mapRingHom (algebraMap K L)))) := by
  let x := fractionParameter a L
  let i := mapRingHom (algebraMap K L)
  have hx := transcendental_fractionParameter a L
  obtain ⟨g, z, hm, ha, hi, hz, hsplit, hgal⟩ :=
    exists_regular_generator (separable_product_of_test hs) a h
  have hz' : eval₂ (aeval x : L[X] →ₐ[L] FractionRing (PowerSeries L)).toRingHom z
      (g.map i) = 0 := by
    rw [eval₂_map, aeval_comp_mapRingHom]
    exact hz
  have hg := isGaloisPolynomial_of_root hx (hm.map _) hi hz' hgal
  have htest (p : K[X][X]) (hp : p ∈ s) :=
    generic_test_of_splitting.{_, _, u} hx (hm.map _) hi hz' ((hs p hp).monic.map i)
      ((hs p hp).irreducible_map L) (splits_of_product hs hsplit hp)
  refine ⟨g, ⟨hm, ?_, ha, derivative_ne_zero_of_galois hg⟩, hg, ?_⟩
  · obtain ⟨p, hp⟩ := hne
    have hle := (htest p hp).1
    rw [(hs p hp).monic.natDegree_map, hm.natDegree_map] at hle
    exact (hs p hp).degree.trans hle
  · intro A _ j hj hg' p hp
    rw [← Polynomial.map_map] at hg' ⊢
    exact (htest p hp).2 A j hj hg'

end HilbertianFields.Haran
