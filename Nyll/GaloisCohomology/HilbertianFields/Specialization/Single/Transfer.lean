/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Factors

/-!
# Irreducibility from pointwise irreducibility

To transfer a factorization out of an ultrapower, represent its two
factors by polynomials of bounded degree. Each nonunit factor has a
positive degree coefficient that stays nonzero almost everywhere.
This gives the converse direction to `eventually_irreducible_of_coeff`.
-/

@[expose] public section

namespace HilbertianFields

open Filter Polynomial

variable {I K : Type*} [Field K] {D : Ultrafilter I}

private theorem represent_nonunit (p : (Germ D.toFilter K)[X]) (hp : p ≠ 0)
    (hu : ¬ IsUnit p) :
    ∃ f : I → K[X], (∀ i, (f i).natDegree ≤ p.natDegree) ∧
      (∀ n, p.coeff n = Germ.coeRingHom D.toFilter (fun i ↦ (f i).coeff n)) ∧
      ∀ᶠ i in D.toFilter, ¬ IsUnit (f i) := by
  have hr (n : ℕ) : ∃ r : I → K, p.coeff n = Germ.coeRingHom D.toFilter r :=
    Germ.inductionOn (p.coeff n) fun r ↦ ⟨r, rfl⟩
  choose r hr using hr
  let f := fun i ↦ ∑ k ∈ Finset.range (p.natDegree + 1), C (r k i) * X ^ k
  have hc (n : ℕ) : p.coeff n = Germ.coeRingHom D.toFilter (fun i ↦ (f i).coeff n) := by
    by_cases hn : n < p.natDegree + 1
    · rw [hr]
      apply Germ.coe_eq.mpr
      refine Eventually.of_forall fun i ↦ ?_
      simp only [f, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range,
        ite_eq_left hn]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n)]
      apply Germ.coe_eq.mpr
      refine Eventually.of_forall fun i ↦ ?_
      simp only [f, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range,
        ite_eq_right hn]
  refine ⟨f, fun i ↦ natDegree_sum_le_of_forall_le _ _ (fun k hk ↦
    (natDegree_C_mul_X_pow_le _ k).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hk))), hc, ?_⟩
  have hd := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_ne_zero_of_nonunit hp hu)
  have hn : p.coeff p.natDegree ≠ 0 := by rw [coeff_natDegree, leadingCoeff_ne_zero]; exact hp
  rw [hc, germ_ne_zero_iff] at hn
  exact hn.mono fun i hi hiu ↦ hi (coeff_eq_zero_of_natDegree_lt
    ((natDegree_eq_zero_of_isUnit hiu).trans_lt hd))

private theorem eventually_eq_of_coeff (f g : I → K[X]) (d : ℕ)
    (hf : ∀ i, (f i).natDegree ≤ d) (hg : ∀ i, (g i).natDegree ≤ d)
    (hc : ∀ n, Germ.coeRingHom D.toFilter (fun i ↦ (f i).coeff n) =
      Germ.coeRingHom D.toFilter (fun i ↦ (g i).coeff n)) :
    ∀ᶠ i in D.toFilter, f i = g i := by
  have he : ∀ᶠ i in D.toFilter, ∀ n ∈ Set.Iic d, (f i).coeff n = (g i).coeff n :=
    (eventually_all_finite (Set.finite_Iic d)).mpr fun n _ ↦ Germ.coe_eq.mp (hc n)
  refine he.mono fun i hi ↦ ?_
  ext n
  obtain h | h := le_or_gt n d
  · exact hi n h
  rw [coeff_eq_zero_of_natDegree_lt ((hf i).trans_lt h),
    coeff_eq_zero_of_natDegree_lt ((hg i).trans_lt h)]

/-- Irreducibility of a bounded pointwise family on an ultrafilter set
implies irreducibility of a positive-degree polynomial with the corresponding
coefficient germs. -/
theorem irreducible_of_eventually_irreducible (p : (Germ D.toFilter K)[X]) (f : I → K[X])
    (hc : ∀ n, p.coeff n = Germ.coeRingHom D.toFilter (fun i ↦ (f i).coeff n))
    (d : ℕ) (hd : ∀ i, (f i).natDegree ≤ d) (hp : 0 < p.natDegree)
    (hi : ∀ᶠ i in D.toFilter, Irreducible (f i)) : Irreducible p := by
  rw [irreducible_iff]
  refine ⟨fun hu ↦ hp.ne' (natDegree_eq_zero_of_isUnit hu), ?_⟩
  intro a b hab
  by_contra! hu
  have hn : a * b ≠ 0 := hab ▸ ne_zero_of_natDegree_gt hp
  obtain ⟨r, hr, hrc, hru⟩ := represent_nonunit a (mul_ne_zero_iff.mp hn).1 hu.1
  obtain ⟨s, hs, hsc, hsu⟩ := represent_nonunit b (mul_ne_zero_iff.mp hn).2 hu.2
  have he : ∀ᶠ i in D.toFilter, f i = r i * s i := by
    apply eventually_eq_of_coeff f (fun i ↦ r i * s i) (d + (a.natDegree + b.natDegree))
      (fun i ↦ (hd i).trans (Nat.le_add_right _ _))
      (fun i ↦ (natDegree_mul_le.trans (Nat.add_le_add (hr i) (hs i))).trans
        (Nat.le_add_left _ _))
    intro n
    rw [← hc, hab, coeff_mul]
    simp only [hrc, hsc, ← map_mul, ← map_sum]
    apply Germ.coe_eq.mpr
    refine Eventually.of_forall fun i ↦ ?_
    simp only [Finset.sum_apply, Pi.mul_apply, coeff_mul]
  obtain ⟨i, hi', he', hr', hs'⟩ := (hi.and (he.and (hru.and hsu))).exists
  exact hs' ((hi'.isUnit_or_isUnit he').resolve_left hr')

end HilbertianFields
