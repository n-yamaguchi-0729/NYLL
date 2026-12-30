/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Diamond.Compositum.Specialization

/-!
# Specialization in Weissauer's theorem

A finite extension of a subfield of a Galois extension is contained
in the compositum with a finite extension of the ground field. Thus
one prescribed slope outside the Galois extension works for all
separable Hilbert sets of the finite extension.
-/

@[expose] public section

namespace HilbertianFields

open IntermediateField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

/-- After restricting scalars, any finite extension in the tower lies
in the compositum of its base with a finite extension of the ground field. -/
theorem exists_finite_compositum_bound (M : IntermediateField K Ω)
    (E : IntermediateField M Ω) [FiniteDimensional M E] :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ E.restrictScalars K ≤ M ⊔ L := by
  obtain ⟨x, hx⟩ := Field.exists_primitive_element M E
  have he : M⟮x.val⟯ = E := by rw [← lift_adjoin_simple, hx, lift_top]
  refine ⟨K⟮x.val⟯, inferInstance, ?_⟩
  rw [← restrictScalars_adjoin_eq_sup, he]

/-- The affine pullback in Weissauer's theorem preserves the Hilbert
filter when the slope belongs to the finite extension but not to the
Galois overfield of its base. -/
theorem tendsto_hilbertFilter_of_weissauer [Infinite K] (M N : IntermediateField K Ω)
    [IsGalois K N] (h : M ≤ N) (E : IntermediateField M Ω)
    [FiniteDimensional M E] {m : E} (hm : (m : Ω) ∉ N) (ι : Type*) :
    Filter.Tendsto (fun a ↦ affineValue (algebraMap K E ∘ a) m)
      (hilbertFilter K (ι ⊕ ι)) (hilbertFilter E ι) := by
  obtain ⟨L, _, hL⟩ := exists_finite_compositum_bound M E
  exact tendsto_hilbertFilter_of_compositum N L (hL.trans (sup_le_sup_right h L))
    (m := m) hm ι

/-- Weissauer's theorem with a constraint on every specialization
coordinate. Any one element of the finite extension outside the Galois
overfield may serve as the slope. -/
theorem IsHilbertian.weissauer_specialization (hK : IsHilbertian K)
    (M N : IntermediateField K Ω) [IsGalois K N] (h : M ≤ N)
    (E : IntermediateField M Ω) [FiniteDimensional M E] {m : E} (hm : (m : Ω) ∉ N)
    {ι : Type} [Finite ι] (s : Finset (Polynomial (MvPolynomial ι E))) (q : MvPolynomial ι E)
    (hq : q ≠ 0)
    (hs : ∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial ι E)))) ∧
      (f.map (algebraMap _ (FractionRing (MvPolynomial ι E)))).Separable) :
    ∃ a b : ι → K,
      (fun i ↦ algebraMap K E (a i) + m * algebraMap K E (b i)) ∈ hilbertSet s q := by
  obtain ⟨L, _, hL⟩ := exists_finite_compositum_bound M E
  exact hK.compositum_specialization N L (hL.trans (sup_le_sup_right h L))
    (m := m) hm s q hq hs

end HilbertianFields
