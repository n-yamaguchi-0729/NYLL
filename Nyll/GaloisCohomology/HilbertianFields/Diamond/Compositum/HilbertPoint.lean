/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Diamond.Compositum.AffineDescent

/-!
# Affine Hilbert points in composita

Let a Galois extension and a finite separable extension generate a
compositum. Any slope outside the Galois extension gives Hilbert
points over every subfield of the compositum containing that slope.
-/

@[expose] public section

namespace HilbertianFields

open IntermediateField Filter Abelian Diamond

variable {K Ω ι I : Type*} [Field K] [Field Ω] [Algebra K Ω]
  {D : Ultrafilter I}

/-- An affine evaluation over an intermediate field commutes with
the embedding of its germs in the ambient extension. -/
theorem germMap_affineValue (N : IntermediateField K Ω) (m : N)
    (x : ι ⊕ ι → Germ D.toFilter K) :
    germMap (K := N) (E := Ω) D ∘ affineValue (germMap (E := N) D ∘ x) m =
      affineValue (germMap (E := Ω) D ∘ x) (m : Ω) := by
  funext i
  simp only [Function.comp_apply, affineValue, map_add, map_mul, AlgHom.commutes, germMap_tower]
  rfl

/-- A Hilbert point over the base gives an affine Hilbert point over
any subextension of a compositum with a finite extension, provided
the chosen slope lies outside the Galois factor. -/
theorem IsHilbertPoint.affineValue_of_compositum [IsGalois K Ω] [Infinite Ω]
    {x : ι ⊕ ι → Germ D.toFilter K} (hx : IsHilbertPoint K x)
    (M L : IntermediateField K Ω) [IsGalois K M] [FiniteDimensional K L]
    {N : IntermediateField K Ω} (hN : N ≤ M ⊔ L) {m : N} (hm : (m : Ω) ∉ M) :
    IsHilbertPoint N (affineValue (germMap (E := N) D ∘ x) m) := by
  obtain ⟨u, hu, hmu⟩ : ∃ u ∈ M.fixingSubgroup, (m : Ω) ≠ u m := by
    by_contra! hf
    apply hm
    rw [← InfiniteGalois.fixedField_fixingSubgroup M]
    exact (mem_fixedField_iff _ _).mpr fun u hu ↦ (hf u hu).symm
  let E := normalClosure K L Ω
  have hsub : M.fixingSubgroup ⊓ E.fixingSubgroup ≤ N.fixingSubgroup := by
    rw [← fixingSubgroup_sup]
    exact fixingSubgroup_le (hN.trans (sup_le_sup_left L.le_normalClosure M))
  let g := germMap (K := K) (E := Ω) D
  let f := germMap (K := N) (E := Ω) D
  let w := affineValue (germMap (E := N) D ∘ x) m
  have he : f ∘ w = affineValue (g ∘ x) (m : Ω) := germMap_affineValue N m x
  have hxΩ : AlgebraicIndependent Ω (g ∘ x) :=
    (hx.independent.map' g.injective).extendScalars Ω
  have hind : AlgebraicIndependent Ω (f ∘ w) := by
    rw [he]
    exact (independent_affineValue hxΩ hmu).restrictScalars
      (algebraMap Ω (adjoin Ω (Set.range (affineValue (g ∘ x) (u m))))).injective
  refine isHilbertPoint_of_embedding f (x := w)
    (hind.restrictScalars (algebraMap N Ω).injective) ?_
  intro z hz
  apply mem_adjoin_of_germMap hind
  rw [he] at hz ⊢
  exact mem_adjoin_of_affine_translate hsub hu hx hmu z hz

end HilbertianFields
