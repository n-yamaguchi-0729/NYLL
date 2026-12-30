/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Specialization.HilbertPoint
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Filter

/-!
# Preservation of Galois groups on Hilbert sets

For a polynomial in one unknown and any family of parameters, separable
over the rational function field, a Hilbert set of specializations
preserves its degree, separability, and the permutation action of its
Galois group. See Fried–Jarden, Lemma 14.1.1.
-/

@[expose] public section

namespace HilbertianFields

open Filter Polynomial

variable {K ι : Type*} [Field K] {p : Polynomial (MvPolynomial ι K)}

/-- Hilbert specialization preserves the degree and separability of a
separable polynomial, together with its Galois action on roots. -/
theorem eventually_sameGaloisAction
    (hp : (p.map (algebraMap _ (FractionRing (MvPolynomial ι K)))).Separable) :
    ∀ᶠ a in hilbertFilter K ι, (p.map (MvPolynomial.eval a)).natDegree = p.natDegree ∧
      (p.map (MvPolynomial.eval a)).Separable ∧
        SameGaloisAction (p.map (algebraMap _ (FractionRing (MvPolynomial ι K))))
          (p.map (MvPolynomial.eval a)) := by
  apply mem_iff_ultrafilter.mpr
  intro D hD
  have hx := isHilbertPoint_iff_tendsto.mpr (tendsto_id.mono_right hD)
  exact hx.eventually_sameGaloisAction hp

/-- The generic and specialized polynomial Galois groups are isomorphic
on a member of the Hilbert filter. -/
theorem eventually_galoisEquiv
    (hp : (p.map (algebraMap _ (FractionRing (MvPolynomial ι K)))).Separable) :
    ∀ᶠ a in hilbertFilter K ι,
      Nonempty ((p.map (algebraMap _ (FractionRing (MvPolynomial ι K)))).Gal ≃*
        (p.map (MvPolynomial.eval a)).Gal) :=
  (eventually_sameGaloisAction hp).mono fun _ ha ↦ ha.2.2.nonempty_mulEquiv

/-- Over a Hilbertian field one can preserve the Galois actions of a finite
family of separable polynomials simultaneously, inside any prescribed
member of the Hilbert filter. -/
theorem IsHilbertian.exists_sameGaloisAction (hK : IsHilbertian K)
    {σ : Type} [Finite σ] {s : Set (σ → K)} (hs : s ∈ hilbertFilter K σ)
    (t : Finset (Polynomial (MvPolynomial σ K)))
    (ht : ∀ f ∈ t, (f.map (algebraMap _ (FractionRing (MvPolynomial σ K)))).Separable) :
    ∃ a ∈ s, ∀ f ∈ t, (f.map (MvPolynomial.eval a)).natDegree = f.natDegree ∧
      (f.map (MvPolynomial.eval a)).Separable ∧
        SameGaloisAction (f.map (algebraMap _ (FractionRing (MvPolynomial σ K))))
          (f.map (MvPolynomial.eval a)) := by
  have := isHilbertian_iff_neBot.mp hK σ
  exact ((eventually_mem_set.mpr hs).and (t.eventually_all.mpr fun f hf ↦
    eventually_sameGaloisAction (ht f hf))).exists

end HilbertianFields
