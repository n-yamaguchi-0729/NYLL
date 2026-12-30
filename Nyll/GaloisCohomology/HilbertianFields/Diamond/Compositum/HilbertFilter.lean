/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Diamond.Compositum.HilbertPoint
public import Nyll.GaloisCohomology.HilbertianFields.Rings.Basic
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Density

/-!
# The affine pullback of a Hilbert set in a compositum

For each prescribed slope outside the Galois factor, the affine
pullback contains a separable Hilbert set over the ground field.
In particular, one may choose the coefficients from any ring of
specializations for that field.
-/

@[expose] public section

namespace HilbertianFields

open IntermediateField Filter Abelian

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

/-- Affine evaluation on pairs of parameters preserves the Hilbert
filter for every subextension of the compositum containing the slope. -/
theorem tendsto_hilbertFilter_of_compositum [Infinite K]
    (M L : IntermediateField K Ω) [IsGalois K M] [FiniteDimensional K L]
    {N : IntermediateField K Ω} (hN : N ≤ M ⊔ L) {m : N} (hm : (m : Ω) ∉ M)
    (ι : Type*) :
    Tendsto (fun a ↦ affineValue (algebraMap K N ∘ a) m)
      (hilbertFilter K (ι ⊕ ι)) (hilbertFilter N ι) := by
  have : Infinite Ω := Infinite.of_injective (algebraMap K Ω) (algebraMap K Ω).injective
  apply (tendsto_hilbertFilter_iff _).mpr
  intro D hx
  have he := hx.affineValue_of_compositum M L hN hm
  rw [← germTuple_affineValue] at he
  exact he

/-- When the ground field admits specialization in a given ring, the affine
coefficients giving a point of a Hilbert set may be chosen in that ring. -/
theorem IsHilbertianOver.compositum_specialization {R : Type*} [CommRing R] [Algebra R K]
    (hK : IsHilbertianOver R K) (M L : IntermediateField K Ω) [IsGalois K M]
    [FiniteDimensional K L] {N : IntermediateField K Ω} (hN : N ≤ M ⊔ L)
    {m : N} (hm : (m : Ω) ∉ M) {ι : Type} [Finite ι]
    (s : Finset (Polynomial (MvPolynomial ι N))) (q : MvPolynomial ι N) (hq : q ≠ 0)
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial ι N)))) ∧
      (f.map (algebraMap _ (FractionRing (MvPolynomial ι N)))).Separable) :
    ∃ a b : ι → R,
      (fun i ↦ algebraMap K N (algebraMap R K (a i)) +
        m * algebraMap K N (algebraMap R K (b i))) ∈ hilbertSet s q := by
  have : Infinite K := hK.isHilbertian.infinite
  obtain ⟨a, ha⟩ := hK.exists_mem_of_tendsto (tendsto_hilbertFilter_of_compositum M L hN hm ι)
    (hilbertSet_mem_hilbertFilter hq hs)
  exact ⟨a ∘ Sum.inl, a ∘ Sum.inr, ha⟩

end HilbertianFields
