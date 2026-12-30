/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Specialization.HilbertFilter
public import Nyll.GaloisCohomology.HilbertianFields.Rings.Extension

/-!
# Specialization over two fields of constants

When extending the constants does not decrease the order of the generic
Galois group, the same is true after specialization on a Hilbert set.
The specialization parameters here lie in the smaller field.
-/

@[expose] public section

namespace HilbertianFields

open Filter Polynomial

variable {ι K L : Type*} [Field K] [Field L] [Algebra K L]

/-- A polynomial family considered over the rational function field of its parameters. -/
noncomputable abbrev genericPolynomial (f : Polynomial (MvPolynomial ι K)) :=
  f.map (algebraMap _ (FractionRing (MvPolynomial ι K)))

private theorem separable_map_fractionRing {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] {F G : Type*} [Field F] [Field G]
    [Algebra R F] [IsFractionRing R F] [Algebra S G] [IsFractionRing S G]
    {f : R[X]} (φ : R →+* S) (hi : Function.Injective φ)
    (hs : (f.map (algebraMap R F)).Separable) :
    ((f.map φ).map (algebraMap S G)).Separable := by
  let ψ := (algebraMap S G).comp φ
  have hj : Function.Injective ψ := (IsFractionRing.injective S G).comp hi
  let e : F →+* G := IsFractionRing.lift (K := F) (g := ψ) hj
  have he : e.comp (algebraMap R F) = ψ := by
    apply RingHom.ext
    intro x
    exact IsFractionRing.lift_algebraMap (K := F) (g := ψ) hj x
  have h := hs.map (f := e)
  rw [Polynomial.map_map, he] at h
  rw [Polynomial.map_map]
  exact h

/-- Extending the constants preserves generic separability. -/
theorem separable_genericPolynomial_map (L : Type*) [Field L] [Algebra K L]
    {f : Polynomial (MvPolynomial ι K)} (hs : (genericPolynomial f).Separable) :
    (genericPolynomial (f.map (MvPolynomial.map (algebraMap K L)))).Separable :=
  separable_map_fractionRing _ (MvPolynomial.map_injective _ (algebraMap K L).injective) hs

/-- If the order of the Galois group is unchanged by extending the constants,
then it is unchanged for specializations in a Hilbert set over the ground field.
We only need the order, rather than a chosen isomorphism. -/
theorem eventually_galois_stable_specialization [Infinite K] [Algebra.EssFiniteType K L]
    {f : Polynomial (MvPolynomial ι K)} (hs : (genericPolynomial f).Separable)
    (hstable : Nat.card (genericPolynomial (f.map (MvPolynomial.map (algebraMap K L)))).Gal =
      Nat.card (genericPolynomial f).Gal) :
    ∀ᶠ a in hilbertFilter K ι,
      let q := f.map (MvPolynomial.eval a)
      q.natDegree = f.natDegree ∧ q.Separable ∧ Nonempty (q.Gal ≃* (genericPolynomial f).Gal) ∧
        Nat.card (q.map (algebraMap K L)).Gal = Nat.card q.Gal := by
  have ht := tendsto_hilbertFilter_of_finiteType (K := K) (L := L) ι
  filter_upwards [eventually_sameGaloisAction hs,
    ht.eventually (eventually_galoisEquiv (separable_genericPolynomial_map L hs))] with a ha hb
  obtain ⟨e⟩ := ha.2.2.nonempty_mulEquiv
  refine ⟨ha.1, ha.2.1, ⟨e.symm⟩, ?_⟩
  have he : (f.map (MvPolynomial.map (algebraMap K L))).map
      (MvPolynomial.eval (algebraMap K L ∘ a)) =
      (f.map (MvPolynomial.eval a)).map (algebraMap K L) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    exact congrArg (fun g => f.map g) (RingHom.ext (fun p =>
      (MvPolynomial.map_eval (algebraMap K L) a p).symm))
  rw [← he]
  obtain ⟨d⟩ := hb
  exact (Nat.card_congr d.toEquiv.symm).trans (hstable.trans (Nat.card_congr e.toEquiv))

end HilbertianFields
