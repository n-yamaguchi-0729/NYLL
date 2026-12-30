/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.ThinSets.Operations
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Dimension
public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Projection

/-!
# Nonthin affine spaces and Hilbertianity

We give the single-equation test on a subset and the thin-set criterion
for Hilbertianity on each positive finite-dimensional affine space.
The zero-dimensional case is excluded from the field criterion.
-/

@[expose] public section

namespace HilbertianFields

open Filter Polynomial Set

variable {K ι κ : Type*} [Field K] {s : Set (ι → K)}

/-- One can test nonthinness with one equation and one exceptional
hypersurface at a time. No irreducibility assumption on the equation
is required. -/
theorem not_isThin_iff_no_root :
    ¬ IsThin s ↔ ∀ (p : Polynomial (MvPolynomial ι K)) (q : MvPolynomial ι K), q ≠ 0 →
      (p.map (algebraMap _ (FractionRing (MvPolynomial ι K)))).Separable →
      (∀ r : FractionRing (MvPolynomial ι K), aeval r p ≠ 0) →
      ∃ a ∈ s, MvPolynomial.eval a q ≠ 0 ∧ ∀ b : K, eval₂ (MvPolynomial.eval a) b p ≠ 0 := by
  constructor
  · intro h p q hq hs hn
    by_contra! he
    apply h
    refine ⟨q, {p}, hq, ?_, fun a ha => ?_⟩
    · intro r hr
      obtain rfl := Finset.mem_singleton.mp hr
      exact ⟨hs, hn⟩
    · exact or_iff_not_imp_left.mpr fun hq' => ⟨p, Finset.mem_singleton_self _, he a ha hq'⟩
  · intro h
    have h' := exists_hilbertPoint_of_no_root (K := K) (Subtype.val : s → ι → K)
    obtain ⟨D, hx⟩ := h' (fun p q hq hs hn => by
      obtain ⟨a, ha, hq', hb⟩ := h p q hq hs hn
      exact ⟨⟨a, ha⟩, hq', hb⟩)
    exact not_isThin_of_hilbertPoint hx (Eventually.of_forall fun a => a.property)

/-- The full affine space is nonthin exactly when its Hilbert filter
is nontrivial. -/
theorem not_isThin_univ_iff_neBot :
    ¬ IsThin (univ : Set (ι → K)) ↔ (hilbertFilter K ι).NeBot := by
  rw [isThin_iff_compl_mem_hilbertFilter, compl_univ, empty_mem_iff_bot, neBot_iff]

/-- Fried–Jarden, Proposition 14.5.3. Hilbertianity is equivalent to
nonthinness of the affine line in the polynomial formulation. -/
theorem isHilbertian_iff_not_isThin_line :
    IsHilbertian K ↔ ¬ IsThin (univ : Set (Unit → K)) := by
  rw [not_isThin_univ_iff_neBot, isHilbertian_iff_one_parameter]

/-- Over a Hilbertian field the full affine space of any finite dimension
is nonthin. The index set can lie in any universe. -/
theorem IsHilbertian.not_isThin_univ (hK : IsHilbertian K) (ι : Type*) [Finite ι] :
    ¬ IsThin (univ : Set (ι → K)) := by
  obtain ⟨D, hx⟩ := hK.exists_hilbertPoint Unit
  obtain ⟨J, U, a, ha⟩ := IsHilbertPoint.finite (ι := ι) (x := id) (f := id) hx
  exact not_isThin_of_hilbertPoint ha (Eventually.of_forall fun _ => mem_univ _)

/-- Nonthinness of any subset in positive dimension forces Hilbertianity
of the underlying field. -/
theorem isHilbertian_of_not_isThin [Nonempty ι] (hs : ¬ IsThin s) : IsHilbertian K := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  apply isHilbertian_iff_one_parameter.mpr
  have : (hilbertFilter K ι).NeBot :=
    not_isThin_univ_iff_neBot.mp fun h => hs (h.mono (subset_univ _))
  exact (tendsto_hilbertFilter_of_injective K (fun _ : Unit => i)
    (Function.injective_of_subsingleton _)).neBot

/-- Testing nonthinness of a single affine space of positive finite
dimension suffices to test Hilbertianity. -/
theorem isHilbertian_iff_not_isThin_univ (ι : Type*) [Finite ι] [Nonempty ι] :
    IsHilbertian K ↔ ¬ IsThin (univ : Set (ι → K)) :=
  ⟨fun hK => hK.not_isThin_univ ι, isHilbertian_of_not_isThin⟩

/-- A coordinate projection pulls back thin sets to thin sets. -/
theorem IsThin.preimage_projection (hs : IsThin s) (i : ι → κ) (hi : Function.Injective i) :
    IsThin ((fun a : κ → K => a ∘ i) ⁻¹' s) :=
  hs.preimage (tendsto_hilbertFilter_of_injective K i hi)

/-- On affine spaces with disjoint lists of parameters a product is thin
if and only if one factor is thin. -/
theorem isThin_product_iff [Infinite K] [Finite κ] {t : Set (κ → K)} :
    IsThin {x : ι ⊕ κ → K | x ∘ Sum.inl ∈ s ∧ x ∘ Sum.inr ∈ t} ↔ IsThin s ∨ IsThin t := by
  constructor
  · intro h
    by_contra! h'
    obtain ⟨D, hs⟩ := exists_hilbertPoint_of_not_isThin h'.1
    obtain ⟨E, ht⟩ := exists_hilbertPoint_of_not_isThin h'.2
    refine not_isThin_of_hilbertPoint (ht.product hs) ?_ h
    exact Eventually.of_forall fun a => ⟨a.1.property, a.2.property⟩
  · rintro (hs | ht)
    · exact (hs.preimage_projection Sum.inl Sum.inl_injective).mono fun _ h => h.1
    · exact (ht.preimage_projection Sum.inr Sum.inr_injective).mono fun _ h => h.2

end HilbertianFields
