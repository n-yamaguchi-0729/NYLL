/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Diamond.Compositum.HilbertFilter
public import Nyll.GaloisCohomology.HilbertianFields.Diamond.Consequences.Compositum

/-!
# Specializations in the finite factor of a compositum

Fried–Jarden, Proposition 15.3.3. It suffices for the finite factor to
lie outside the Galois factor. In fact every prescribed slope in the
difference works simultaneously in all coordinates.
-/

@[expose] public section

namespace HilbertianFields

open IntermediateField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

/-- Every separable Hilbert set over a subfield of the compositum
containing a prescribed slope outside the Galois factor meets the
ground-field span of one and that slope in every coordinate. -/
theorem IsHilbertian.compositum_specialization (hK : IsHilbertian K)
    (M L : IntermediateField K Ω) [IsGalois K M] [FiniteDimensional K L]
    {N : IntermediateField K Ω} (hN : N ≤ M ⊔ L) {m : N} (hm : (m : Ω) ∉ M)
    {ι : Type} [Finite ι] (s : Finset (Polynomial (MvPolynomial ι N))) (q : MvPolynomial ι N)
    (hq : q ≠ 0)
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial ι N)))) ∧
      (f.map (algebraMap _ (FractionRing (MvPolynomial ι N)))).Separable) :
    ∃ a b : ι → K,
      (fun i ↦ algebraMap K N (a i) + m * algebraMap K N (b i)) ∈ hilbertSet s q :=
  (isHilbertianOver_self_iff.mpr hK).compositum_specialization M L hN hm s q hq hs

/-- **Fried–Jarden, Proposition 15.3.3.** If a finite extension is not
contained in a Galois extension of a Hilbertian field, every separable
Hilbert set of their compositum contains a tuple from the finite factor.
The intersection of the two fields may be larger than the base. -/
theorem IsHilbertian.compositum_meets (hK : IsHilbertian K)
    (M L : IntermediateField K Ω) [IsGalois K M] [FiniteDimensional K L] (hn : ¬ L ≤ M)
    {ι : Type} [Finite ι] (s : Finset (Polynomial (MvPolynomial ι ↥(M ⊔ L))))
    (q : MvPolynomial ι ↥(M ⊔ L)) (hq : q ≠ 0)
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial ι ↥(M ⊔ L))))) ∧
      (f.map (algebraMap _ (FractionRing (MvPolynomial ι ↥(M ⊔ L))))).Separable) :
    ∃ c : ι → L, inclusion (show L ≤ M ⊔ L from le_sup_right) ∘ c ∈ hilbertSet s q := by
  obtain ⟨m, hmL, hm⟩ := not_le_iff_exists_mem_notMem.mp hn
  let i := inclusion (show L ≤ M ⊔ L from le_sup_right)
  let t : L := ⟨m, hmL⟩
  have ht : (i t : Ω) ∉ M := hm
  obtain ⟨a, b, ha⟩ := hK.compositum_specialization M L le_rfl ht s q hq hs
  refine ⟨fun j ↦ algebraMap K L (a j) + t * algebraMap K L (b j), ?_⟩
  simp only [Function.comp_def, map_add, map_mul, AlgHom.commutes]
  exact ha

end HilbertianFields
