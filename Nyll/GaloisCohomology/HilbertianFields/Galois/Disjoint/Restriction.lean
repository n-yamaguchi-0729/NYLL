/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Disjoint.Stability

/-!
# A single test for stability inside an overfield

The Galois group embeds into the original one on extending the constants.
Consequently unchanged order over the ambient field implies unchanged
order over all its intermediate fields. This allows a single test over
the separable closure for constructions inside that field.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial

variable {K L Ω : Type*} [Field K] [Field L] [Field Ω]

/-- Restriction to the roots embeds the Galois group after extension of
scalars into the original Galois group. No separability hypothesis is needed. -/
theorem exists_injective_gal_map (φ : K →+* L) (p : K[X]) :
    ∃ e : (p.map φ).Gal →* p.Gal, Function.Injective e := by
  let : Algebra K L := φ.toAlgebra
  let q := p.map φ
  let E := q.SplittingField
  have : Fact (p.map (algebraMap K E)).Splits := by
    rw [IsScalarTower.algebraMap_eq K L E, ← Polynomial.map_map]
    exact ⟨SplittingField.splits q⟩
  refine ⟨(Gal.restrict p E).comp (AlgEquiv.restrictScalarsHom K), ?_⟩
  intro g h he
  apply Gal.ext q
  intro x hx
  have hx' : x ∈ p.rootSet E := by
    rw [← rootSet_map E L p]
    exact hx
  change Gal.restrict p E (g.restrictScalars K) = Gal.restrict p E (h.restrictScalars K) at he
  change g.restrictScalars K x = h.restrictScalars K x
  exact (Gal.restrict_smul (g.restrictScalars K) ⟨x, hx'⟩).symm.trans
    ((congrArg (fun σ : p.Gal => (σ • (⟨x, hx'⟩ : p.rootSet E)).val) he).trans
      (Gal.restrict_smul (h.restrictScalars K) ⟨x, hx'⟩))

/-- The Galois group cannot increase in order under a field embedding. -/
theorem card_gal_map_le (φ : K →+* L) (p : K[X]) :
    Nat.card (p.map φ).Gal ≤ Nat.card p.Gal := by
  obtain ⟨e, he⟩ := exists_injective_gal_map φ p
  exact Nat.card_le_card_of_injective e he

private theorem card_gal_fractionRing_map_le {R S F G : Type*}
    [CommRing R] [CommRing S] [IsDomain S] [Field F] [Field G]
    [Algebra R F] [IsFractionRing R F] [Algebra S G] [IsFractionRing S G]
    (φ : R →+* S) (hi : Function.Injective φ) (p : R[X]) :
    Nat.card ((p.map φ).map (algebraMap S G)).Gal ≤ Nat.card (p.map (algebraMap R F)).Gal := by
  let e : F →+* G := IsFractionRing.map hi
  have he : e.comp (algebraMap R F) = (algebraMap S G).comp φ := by
    unfold e IsFractionRing.map
    exact IsLocalization.map_comp _
  have h := card_gal_map_le e (p.map (algebraMap R F))
  rw [Polynomial.map_map, he] at h
  rw [Polynomial.map_map]
  exact h

variable {ι : Type*}

/-- Extending the constants can only decrease the order of the generic group. -/
theorem card_gal_genericPolynomial_map_le (φ : K →+* L) (p : Polynomial (MvPolynomial ι K)) :
    Nat.card (genericPolynomial (p.map (MvPolynomial.map φ))).Gal ≤
      Nat.card (genericPolynomial p).Gal :=
  card_gal_fractionRing_map_le _ (MvPolynomial.map_injective _ φ.injective) p

/-- Stability of the generic Galois group order over a single overfield
implies stability over all its intermediate fields, finite or infinite.
In particular one may take the separable closure as ambient field. -/
theorem card_gal_genericPolynomial_intermediate_of_eq [Algebra K Ω]
    {p : Polynomial (MvPolynomial ι K)}
    (h : Nat.card (genericPolynomial (p.map (MvPolynomial.map (algebraMap K Ω)))).Gal =
      Nat.card (genericPolynomial p).Gal) (F : IntermediateField K Ω) :
    Nat.card (genericPolynomial (p.map (MvPolynomial.map (algebraMap K F)))).Gal =
      Nat.card (genericPolynomial p).Gal := by
  refine le_antisymm (card_gal_genericPolynomial_map_le _ _) ?_
  have he : (MvPolynomial.map (σ := ι) (algebraMap F Ω)).comp (MvPolynomial.map (algebraMap K F)) =
      MvPolynomial.map (algebraMap K Ω) := by
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply, MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq K F Ω]
  have hl := card_gal_genericPolynomial_map_le (algebraMap F Ω)
    (p.map (MvPolynomial.map (algebraMap K F)))
  rw [Polynomial.map_map, he, h] at hl
  exact hl

end HilbertianFields
