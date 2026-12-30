/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Abelian.Center
public import Nyll.GaloisCohomology.HilbertianFields.Galois.FiniteExtension
public import Mathlib.FieldTheory.Galois.Abelian

/-!
# Kuyk's theorem on abelian extensions of Hilbertian fields

See Fried–Jarden, Theorem 19.2.3. For a proper abelian extension the
proof gives specializations with all coordinates in the span of `1`
and any prescribed element outside the base field.
-/

@[expose] public section

namespace HilbertianFields

variable {K : Type*} [Field K]

/-- In an abelian extension any slope outside the base field works for
every separable Hilbert set. -/
theorem IsHilbertian.abelian_specialization (hK : IsHilbertian K)
    {Ω : Type*} [Field Ω] [Algebra K Ω] [IsAbelianGalois K Ω]
    {m : Ω} (hm : m ∉ Set.range (algebraMap K Ω))
    {ι : Type} [Finite ι] (s : Finset (Polynomial (MvPolynomial ι Ω))) (q : MvPolynomial ι Ω)
    (hq : q ≠ 0)
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial ι Ω)))) ∧
      (f.map (algebraMap _ (FractionRing (MvPolynomial ι Ω)))).Separable) :
    ∃ a b : ι → K,
      (fun i ↦ algebraMap K Ω (a i) + m * algebraMap K Ω (b i)) ∈ hilbertSet s q := by
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed, not_forall] at hm
  obtain ⟨u, hu⟩ := hm
  have hc : u ∈ Subgroup.center Gal(Ω/K) := by rw [Subgroup.center_eq_top]; exact Subgroup.mem_top _
  exact hK.central_specialization hc (Ne.symm hu) s q hq hs

/-- **Kuyk's theorem.** Every abelian extension of a Hilbertian field is
Hilbertian, with no finiteness restriction. -/
theorem IsHilbertian.abelian_extension (hK : IsHilbertian K) (Ω : Type*) [Field Ω]
    [Algebra K Ω] [IsAbelianGalois K Ω] : IsHilbertian Ω := by
  by_cases h : Function.Surjective (algebraMap K Ω)
  · have : FiniteDimensional K Ω := FiniteDimensional.of_surjective (Algebra.linearMap K Ω) h
    exact hK.finite_extension Ω
  obtain ⟨m, hm⟩ := not_forall.mp h
  intro ι _ s q hq hs
  obtain ⟨a, b, he⟩ := hK.abelian_specialization (m := m) hm s q hq hs
  exact ⟨_, he⟩

end HilbertianFields
