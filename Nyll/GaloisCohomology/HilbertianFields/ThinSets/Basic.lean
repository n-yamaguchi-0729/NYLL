/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Criteria

/-!
# Thin subsets of affine space by polynomial obstructions

We use the polynomial formulation for affine space from Fried–Jarden,
§14.5. A thin set is covered by an exceptional hypersurface and finitely
many loci on which a generically separable equation without a rational
function root acquires a rational root. The definition concerns affine
coordinates and does not define thin subsets of arbitrary varieties.

The complement of a thin set belongs to the Hilbert filter. Conversely,
failure of thinness gives a Hilbert point represented by tuples from
the set, hence the set meets every member of the filter.
-/

@[expose] public section

namespace HilbertianFields

open Filter Polynomial

variable {K ι : Type*} [Field K] {s : Set (ι → K)}

/-- Thinness in affine coordinates, allowing a finite family of polynomial
equations. Separability and absence of roots are tested over the rational
function field, while the exceptional locus is given by one nonzero
polynomial in the parameters. -/
def IsThin (s : Set (ι → K)) : Prop :=
  ∃ (q : MvPolynomial ι K) (T : Finset (Polynomial (MvPolynomial ι K))), q ≠ 0 ∧
    (∀ p ∈ T, (p.map (algebraMap _ (FractionRing (MvPolynomial ι K)))).Separable ∧
      ∀ r : FractionRing (MvPolynomial ι K), aeval r p ≠ 0) ∧
    ∀ a ∈ s, MvPolynomial.eval a q = 0 ∨
      ∃ p ∈ T, ∃ b : K, eval₂ (MvPolynomial.eval a) b p = 0

/-- A generically separable equation without a rational function root
has no rational root after specialization on a Hilbert set. -/
theorem eventually_eval₂_ne_zero_of_no_root {p : Polynomial (MvPolynomial ι K)}
    (hs : (p.map (algebraMap _ (FractionRing (MvPolynomial ι K)))).Separable)
    (hn : ∀ r : FractionRing (MvPolynomial ι K), aeval r p ≠ 0) :
    ∀ᶠ a in hilbertFilter K ι, ∀ b : K, eval₂ (MvPolynomial.eval a) b p ≠ 0 := by
  apply mem_iff_ultrafilter.mpr
  intro D hD
  have hx := isHilbertPoint_iff_tendsto.mpr (tendsto_id.mono_right hD)
  change ∀ᶠ a in D.toFilter, ∀ b : K, eval₂ (MvPolynomial.eval a) b p ≠ 0
  by_contra h
  have he := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp h)
  have bad (a : ι → K) (ha : ¬ ∀ b : K, eval₂ (MvPolynomial.eval a) b p ≠ 0) :
      ∃ b : K, eval₂ (MvPolynomial.eval a) b p = 0 := by
    by_contra! h'
    exact ha h'
  choose! b hb using bad
  apply hx.eval₂_ne_zero hs hn (Germ.coeRingHom D.toFilter b)
  rw [eval₂_germTuple]
  exact Germ.coe_eq.mpr (he.mono hb)

/-- The complement of any thin subset contains a separable Hilbert set. -/
theorem IsThin.compl_mem_hilbertFilter (h : IsThin s) : sᶜ ∈ hilbertFilter K ι := by
  obtain ⟨q, T, hq, hT, hs⟩ := h
  have hroot : ∀ᶠ a in hilbertFilter K ι,
      ∀ p ∈ T, ∀ b : K, eval₂ (MvPolynomial.eval a) b p ≠ 0 :=
    T.eventually_all.mpr fun p hp =>
      eventually_eval₂_ne_zero_of_no_root (hT p hp).1 (hT p hp).2
  have hq' := hilbertSet_mem_hilbertFilter (s := ∅) hq (by simp only [Finset.notMem_empty,
    false_implies, implies_true])
  filter_upwards [hq', hroot] with a ha hn
  intro hmem
  obtain ⟨p, hp, b, hb⟩ := (hs a hmem).resolve_left ha.1
  exact hn p hp b hb

/-- Every nonthin subset supplies a Hilbert point whose representatives
all lie in the subset. -/
theorem exists_hilbertPoint_of_not_isThin (h : ¬ IsThin s) :
    ∃ D : Ultrafilter s, IsHilbertPoint K (germTuple D Subtype.val) := by
  apply exists_hilbertPoint_of_no_root
  intro p q hq hs hn
  by_contra hbad
  apply h
  refine ⟨q, {p}, hq, ?_, fun a ha => ?_⟩
  · intro r hr
    obtain rfl := Finset.mem_singleton.mp hr
    exact ⟨hs, hn⟩
  · by_cases he : MvPolynomial.eval a q = 0
    · exact Or.inl he
    · right
      refine ⟨p, Finset.mem_singleton_self _, ?_⟩
      by_contra! h'
      exact hbad ⟨⟨a, ha⟩, he, h'⟩

/-- The affine polynomial definition of thinness is equivalent to the
complement belonging to the Hilbert filter. -/
theorem isThin_iff_compl_mem_hilbertFilter :
    IsThin s ↔ sᶜ ∈ hilbertFilter K ι := by
  refine ⟨IsThin.compl_mem_hilbertFilter, fun h => ?_⟩
  by_contra hn
  obtain ⟨D, hx⟩ := exists_hilbertPoint_of_not_isThin hn
  obtain ⟨a, ha⟩ := ((isHilbertPoint_iff_tendsto.mp hx).eventually
    (eventually_mem_set.mpr h)).exists
  exact ha a.property

end HilbertianFields
