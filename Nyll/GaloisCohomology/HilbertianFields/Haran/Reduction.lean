/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Haran.GenericTest
public import Nyll.GaloisCohomology.HilbertianFields.Haran.Lifting.Splitting
public import Nyll.GaloisCohomology.HilbertianFields.Haran.Specialization.TestEquation

/-!
# Reduction to one absolutely irreducible Galois equation

The one-parameter form of Fried–Jarden, Lemma 14.1.4. We may start
with an entire Hilbert subset of the line and end with a single equation
whose good specializations need no additional exclusions.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial Filter

universe u

variable {K : Type u} [Field K] [Infinite K]

/-- Simultaneous irreducibility of a finite nonempty family of absolute
equations follows from a single Galois specialization over a suitable
finite Galois extension of the constants. -/
theorem Haran.exists_test_equation {s : Finset K[X][X]} (hne : s.Nonempty)
    (hs : ∀ p ∈ s, Haran.IsTestEquation p) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (_ : IsGalois K L) (g : K[X][X]), Haran.IsTestEquation g ∧
      IsGaloisPolynomial ((g.map (mapRingHom (algebraMap K L))).map
        (algebraMap L[X] (FractionRing L[X]))) ∧
      ∀ a : K, Irreducible (g.map ((algebraMap K L).comp (evalRingHom a))) →
        ∀ p ∈ s, Irreducible (p.map (evalRingHom a)) := by
  have hm : (∏ p ∈ s, p).Monic := monic_prod_of_monic s id fun p hp => (hs p hp).monic
  obtain ⟨a, L, hL, alg, hd, hgal, hsp⟩ :=
    Haran.exists_splitting_parameterMap hm (Haran.separable_product_of_test hs)
  obtain ⟨g, hg, hG, hgen⟩ := Haran.exists_generic_test.{u} hne hs a hsp
  exact ⟨L, hL, alg, hd, hgal, Haran.exists_test_equation_of_generic hg hG s hgen⟩

/-- Each member of the Hilbert filter on the line contains the locus
of irreducible specializations of a single absolute equation which is
Galois over an extended rational function field. -/
theorem exists_galois_equation_subset {t : Set (Unit → K)} (ht : t ∈ hilbertFilter K Unit) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L)
      (_ : IsGalois K L) (g : K[X][X]), Haran.IsTestEquation g ∧
      IsGaloisPolynomial ((g.map (mapRingHom (algebraMap K L))).map
        (algebraMap L[X] (FractionRing L[X]))) ∧
      ∀ a : K, Irreducible (g.map ((algebraMap K L).comp (evalRingHom a))) →
        (fun _ => a) ∈ t := by
  classical
  obtain ⟨s, hs, hst⟩ := (hilbertFilter_hasBasis_absolute K Unit).mem_iff.mp ht
  let p₀ := (quadraticFamily (MvPolynomial.X (R := K) ())).scaleRoots 1
  let j := (MvPolynomial.uniqueAlgEquiv K Unit).toRingEquiv.toRingHom
  let S := (insert p₀ s).image fun p => p.map j
  have hS : ∀ p ∈ S, Haran.IsTestEquation p := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    apply Haran.isTestEquation_of_absolute
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact isAbsoluteRootObstruction_quadratic () one_ne_zero
    exact hs q hq
  have hn : S.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_insert_self p₀ s)⟩
  obtain ⟨L, hL, alg, hd, hgal, g, hg, hG, ha⟩ := Haran.exists_test_equation hn hS
  refine ⟨L, hL, alg, hd, hgal, g, hg, hG, fun a hi => hst ?_⟩
  intro p hp b
  have he := ha a hi (p.map j) (Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem hp))
  rw [Polynomial.map_map, show (evalRingHom a).comp j =
    MvPolynomial.eval (fun _ : Unit => a) from
      evalRingHom_comp_uniqueAlgEquiv (fun _ : Unit => a)] at he
  rw [eval₂_eq_eval_map]
  exact eval_ne_zero_of_irreducible he (by
    rw [(hs p hp).monic.natDegree_map]
    have := (hs p hp).degree
    omega) b

end HilbertianFields
