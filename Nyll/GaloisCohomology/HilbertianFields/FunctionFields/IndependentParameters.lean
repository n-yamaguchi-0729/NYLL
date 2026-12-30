/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Rings.Polynomial
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.IndependentChoices
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Affine

/-!
# Algebraically independent specializations in function fields

Each coordinate can be chosen as a nonconstant polynomial in its own
prescribed independent parameter. This proves Fried–Jarden, Proposition
14.4.3, without a separability assumption on the function field.
-/

@[expose] public section

namespace HilbertianFields

open Filter Polynomial

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]
  [Algebra.EssFiniteType K L] [Finite ι]

/-- Choose a nonconstant polynomial in each of the given transcendental
elements. The elements need not be independent for this assertion. -/
theorem exists_nonconstant_polynomial_specialization {t : ι → L}
    (ht : ∀ i, Transcendental K (t i)) {H : Set (ι → L)} (hH : H ∈ hilbertFilter L ι) :
    ∃ p : ι → K[X], (∀ i, (p i).natDegree ≠ 0) ∧ (fun i => aeval (t i) (p i)) ∈ H := by
  let f : ι → K[X] → L := fun i => aeval (t i)
  have he (i : ι) : (comap (fun a => f i ∘ a) (hilbertFilter L Unit)).NeBot := by
    apply comap_neBot_iff.mpr
    intro U hU
    obtain ⟨s, q, hq, hs, hu⟩ := mem_hilbertFilter_iff.mp hU
    obtain ⟨a, ha⟩ := exists_polynomial_specialization_of_transcendental (ht i) s q hq hs
    exact ⟨a, hu ha⟩
  have hne : ∀ i, t i ≠ 0 := fun i => (ht i).ne_zero
  have hh := tendsto_def.mp (tendsto_hilbertFilter_affine hne (fun _ => 0)) H hH
  obtain ⟨a, ha, hz⟩ := exists_mem_hilbertFilter_pi (f := f) he
    (inter_mem hh (eventually_forall_ne_zero_hilbertFilter L ι))
  refine ⟨fun i => X * a i, fun i => ?_, ?_⟩
  · have hn : a i ≠ 0 := fun hi => hz i (by simp only [hi, map_zero, f])
    rw [natDegree_X_mul hn]
    exact Nat.succ_ne_zero _
  · change (fun i => t i * f i (a i) + 0) ∈ H at ha
    simpa only [map_mul, aeval_X, add_zero, f] using ha

/-- A Hilbert set of dimension at most the transcendence degree has
a point with coordinates algebraically independent over the base. -/
theorem exists_algebraicIndependent_mem {t : ι → L} (ht : AlgebraicIndependent K t)
    {H : Set (ι → L)} (hH : H ∈ hilbertFilter L ι) :
    ∃ a ∈ H, AlgebraicIndependent K a := by
  obtain ⟨p, hp, ha⟩ :=
    exists_nonconstant_polynomial_specialization (fun i => ht.transcendental i) hH
  refine ⟨_, ha, ht.polynomial_aeval_of_transcendental fun i => ?_⟩
  have hn : p i ≠ 0 := fun hi => hp i (by rw [hi, natDegree_zero])
  exact (p i).transcendental (hp i)
    (mem_nonZeroDivisors_of_ne_zero (leadingCoeff_ne_zero.mpr hn))

end HilbertianFields
