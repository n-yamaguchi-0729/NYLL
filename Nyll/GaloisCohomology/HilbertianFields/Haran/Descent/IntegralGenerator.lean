/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Haran.Descent.Denominators
public import Nyll.GaloisCohomology.HilbertianFields.Haran.Descent.Generator
public import Nyll.GaloisCohomology.HilbertianFields.Haran.ParameterField

/-!
# An integral invariant generator

Clear denominators of the invariant primitive element. The resulting
element satisfies a monic irreducible equation over the polynomial
ring, and generates the same splitting field over the larger constants.
-/

@[expose] public section

namespace HilbertianFields.Haran

open IntermediateField Polynomial

variable {K L E : Type*} [Field K] [Field L] [Field E]
  [Algebra K L] [Algebra K E] [Algebra L E] [IsScalarTower K L E]
  [FiniteDimensional K L] [IsGalois K L]

/-- A splitting field with an invariant generator satisfying a monic
irreducible polynomial equation over the original parameter ring. -/
theorem exists_integral_invariant_generator (ρ : Gal(L/K) →* Gal(E/K))
    (hρ : ∀ σ a, ρ σ (algebraMap L E a) = algebraMap L E (σ a))
    {x : E} (hx : Transcendental K x) (hfix : ∀ σ, ρ σ x = x)
    {p : K[X][X]} (hsep : (p.map (algebraMap K[X] (FractionRing K[X]))).Separable)
    (hs : (p.map (aeval x : K[X] →ₐ[K] E).toRingHom).Splits) :
    ∃ z : E, (∀ σ, ρ σ z = z) ∧
      (∃ g : K[X][X], g.Monic ∧ Irreducible g ∧
        eval₂ (aeval x : K[X] →ₐ[K] E).toRingHom z g = 0) ∧
      IsSplittingField L⟮x⟯ L⟮x⟯⟮z⟯
        (p.map (aeval (⟨x, mem_adjoin_simple_self L x⟩ : L⟮x⟯) : K[X] →ₐ[K] L⟮x⟯).toRingHom) ∧
      IsGalois L⟮x⟯ L⟮x⟯⟮z⟯ := by
  obtain ⟨y, hy, hsy, hsplit, hgal⟩ := exists_invariant_generator ρ hρ hx hfix hsep hs
  have hB : Set.range (algebraMap K⟮x⟯ E) ⊆ Set.range (algebraMap L⟮x⟯ E) := by
    rw [← adjoin_eq_range_algebraMap_adjoin K {x}, ← adjoin_eq_range_algebraMap_adjoin L {x}]
    refine (adjoin_subset_adjoin_iff K).mpr ⟨?_, subset_adjoin _ _⟩
    rintro _ ⟨a, rfl⟩
    rw [IsScalarTower.algebraMap_apply K L E]
    exact L⟮x⟯.algebraMap_mem _
  let t : K⟮x⟯ := ⟨x, mem_adjoin_simple_self K x⟩
  let : Algebra K[X] K⟮x⟯ := (aeval t : K[X] →ₐ[K] K⟮x⟯).toRingHom.toAlgebra
  let : Algebra K[X] E := (aeval x : K[X] →ₐ[K] E).toRingHom.toAlgebra
  have : IsFractionRing K[X] K⟮x⟯ := isFractionRing_adjoin_transcendental hx
  have : IsScalarTower K[X] K⟮x⟯ E :=
    IsScalarTower.of_algebraMap_eq fun f ↦ aeval_algebraMap_apply E t f
  obtain ⟨z, hz, hg, he⟩ := exists_integral_invariant_multiple K[X] (parameterAction ρ hfix)
    hB hsy.isIntegral hy
  refine ⟨z, hz, hg, ?_⟩
  rw [he]
  exact ⟨hsplit, hgal⟩

end HilbertianFields.Haran
