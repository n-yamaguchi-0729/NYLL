/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Abelian.Points
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Criteria
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Density

/-!
# Galois extensions with nontrivial center

A slope moved by a central automorphism suffices for all separable Hilbert
sets of the extension. In particular they meet a fixed two-dimensional
vector space over the ground field in every coordinate.
-/

@[expose] public section

namespace HilbertianFields

open Abelian

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

/-- Every separable Hilbert set over a Galois extension meets the span of
`1` and any element moved by a central automorphism. -/
theorem IsHilbertian.central_specialization (hK : IsHilbertian K)
    {u : Gal(Ω/K)} (hu : u ∈ Subgroup.center Gal(Ω/K)) {m : Ω} (hm : m ≠ u m)
    {ι : Type} [Finite ι] (s : Finset (Polynomial (MvPolynomial ι Ω))) (q : MvPolynomial ι Ω)
    (hq : q ≠ 0)
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial ι Ω)))) ∧
      (f.map (algebraMap _ (FractionRing (MvPolynomial ι Ω)))).Separable) :
    ∃ a b : ι → K,
      (fun i ↦ algebraMap K Ω (a i) + m * algebraMap K Ω (b i)) ∈ hilbertSet s q := by
  have : Infinite K := hK.infinite
  have : Infinite Ω := Infinite.of_injective (algebraMap K Ω) (algebraMap K Ω).injective
  obtain ⟨D, hx⟩ := hK.exists_hilbertPoint (ι ⊕ ι)
  have he := hx.affineValue_of_central hu hm
  rw [← germTuple_affineValue] at he
  obtain ⟨a, ha⟩ := (he.eventually_mem_hilbertSet s q hq hs).exists
  exact ⟨a ∘ Sum.inl, a ∘ Sum.inr, ha⟩

/-- A Galois extension of a Hilbertian field is Hilbertian if its Galois
group has nontrivial center. -/
theorem IsHilbertian.of_center_ne_bot (hK : IsHilbertian K)
    (h : Subgroup.center Gal(Ω/K) ≠ ⊥) : IsHilbertian Ω := by
  obtain ⟨u, hu, m, hm⟩ : ∃ u ∈ Subgroup.center Gal(Ω/K), ∃ m : Ω, m ≠ u m := by
    by_contra! hf
    exact h ((Subgroup.eq_bot_iff_forall _).mpr fun u hu ↦ AlgEquiv.ext fun a ↦ (hf u hu a).symm)
  intro ι _ s q hq hs
  obtain ⟨a, b, he⟩ := hK.central_specialization hu hm s q hq hs
  exact ⟨_, he⟩

end HilbertianFields
