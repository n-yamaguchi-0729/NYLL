/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.GermAction

/-!
# Finite permutation actions in a field of germs

A finite set of distinct germs can be represented by distinct values
almost everywhere. To transfer a finite permutation group, first choose
one family of automorphisms lifting each permutation. In the converse
direction a diagonal choice rules out any additional permutation.
-/

@[expose] public section

namespace HilbertianFields

open Filter

variable {I R K Ω : Type*} [Field K] [Field Ω] [Finite R] {D : Ultrafilter I}

/-- Distinct members of a finite family of germs are simultaneously
distinct on a set of the ultrafilter. -/
theorem eventually_injective_of_injective_germTuple (r : I → R → Ω)
    (hr : Function.Injective (germTuple D r)) :
    ∀ᶠ i in D.toFilter, Function.Injective (r i) := by
  suffices ∀ᶠ i in D.toFilter, ∀ x y, r i x = r i y → x = y from
    this.mono fun _ hi _ _ ↦ hi _ _
  refine eventually_all.mpr fun x ↦ eventually_all.mpr fun y ↦ ?_
  by_cases h : x = y
  · exact Eventually.of_forall fun _ _ ↦ h
  have hn : ¬ ∀ᶠ i in D.toFilter, r i x = r i y :=
    fun he ↦ h (hr (Germ.coe_eq.mpr he))
  exact (Ultrafilter.eventually_not.mpr hn).mono fun _ hi hxy ↦ (hi hxy).elim

private theorem eventually_forall_of_diagonal {A : Type*} [Nonempty A] {l : Filter I}
    {p : I → A → Prop} (h : ∀ f : I → A, ∀ᶠ i in l, p i (f i)) :
    ∀ᶠ i in l, ∀ a, p i a := by
  have hex (i : I) (hi : ∃ a, ¬p i a) : ∃ a, ¬p i a := hi
  choose! f hf using hex
  filter_upwards [h f] with i hi a
  exact by_contra fun ha ↦ hf i ⟨a, ha⟩ hi

/-- If the action of families of automorphisms on a finite set of germs
induces exactly a given finite group of permutations, then the same
permutations occur for the representatives almost everywhere. -/
theorem eventually_germ_permutations [Algebra K Ω]
    {G : Type*} [Group G] [Finite G] [MulAction G R] (r : I → R → Ω)
    (τ : (I → Gal(Ω/K)) → G) (hτ : Function.Surjective τ)
    (h : ∀ σ x, germAction D σ (germTuple D r x) = germTuple D r (τ σ • x)) :
    ∀ᶠ i in D.toFilter,
      (∀ g : G, ∃ σ : Gal(Ω/K), ∀ x, σ (r i x) = r i (g • x)) ∧
        ∀ σ : Gal(Ω/K), ∃ g : G, ∀ x, σ (r i x) = r i (g • x) := by
  have hrep (σ : I → Gal(Ω/K)) :
      ∀ᶠ i in D.toFilter, ∀ x, σ i (r i x) = r i (τ σ • x) :=
    eventually_all.mpr fun x ↦ Germ.coe_eq.mp (h σ x)
  apply Eventually.and
  · apply eventually_all.mpr
    intro g
    obtain ⟨σ, rfl⟩ := hτ g
    exact (hrep σ).mono fun i hi ↦ ⟨σ i, hi⟩
  · exact eventually_forall_of_diagonal fun σ ↦ (hrep σ).mono fun _ hi ↦ ⟨τ σ, hi⟩

end HilbertianFields
