/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Specialization.Single.Transfer
public import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# From a generic implication to a principal open set

An implication among irreducibility conditions that holds after every
embedding of the parameter ring into a field holds on a principal open
set of specializations. We use the two directions of transfer of
irreducibility along an ultrafilter of hypothetical counterexamples.
-/

@[expose] public section

namespace HilbertianFields

open Filter Polynomial

universe u v

variable {K : Type u} [Field K] {ι : Type v}

/-- A condition that holds almost everywhere along every ultrafilter of
algebraically independent germs holds on some principal open set. -/
theorem exists_principal_open_of_generic (P : (ι → K) → Prop)
    (h : ∀ D : Ultrafilter (ι → K), AlgebraicIndependent K (germTuple D id) →
      ∀ᶠ a in D.toFilter, P a) :
    ∃ q : MvPolynomial ι K, q ≠ 0 ∧ ∀ a, MvPolynomial.eval a q ≠ 0 → P a := by
  classical
  by_contra! hf
  let Q := {q : MvPolynomial ι K // q ≠ 0}
  have hbad (s : Finset Q) : ∃ a : ι → K, (∀ q ∈ s, MvPolynomial.eval a q.val ≠ 0) ∧
      ¬ P a := by
    obtain ⟨a, ha, hb⟩ := hf (∏ q ∈ s, q.val)
      (Finset.prod_ne_zero_iff.mpr fun q _ ↦ q.property)
    rw [map_prod, Finset.prod_ne_zero_iff] at ha
    exact ⟨a, ha, hb⟩
  choose x hx using hbad
  let U : Ultrafilter (Finset Q) := Ultrafilter.of atTop
  have hi : AlgebraicIndependent K (germTuple (U.map x) id) := by
    apply (algebraicIndependent_germTuple_iff _ _).mpr
    intro q hq
    rw [Ultrafilter.coe_map, eventually_map]
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    let t : Q := ⟨q, hq⟩
    exact (eventually_ge_atTop ({t} : Finset Q)).mono fun s hs ↦
      (hx s).1 t (hs (Finset.mem_singleton_self t))
  have he := h (U.map x) hi
  rw [Ultrafilter.coe_map, eventually_map] at he
  obtain ⟨s, hs⟩ := he.exists
  exact (hx s).2 hs

/-- A generic irreducibility test for a finite family suffices outside
the vanishing locus of one nonzero polynomial in the parameters. -/
theorem exists_exception_of_generic_test (p : Polynomial (MvPolynomial ι K))
    (hp : 0 < p.natDegree) (s : Finset (Polynomial (MvPolynomial ι K)))
    (hgen : ∀ (A : Type (max u v)) [Field A] (j : MvPolynomial ι K →+* A),
      Function.Injective j → Irreducible (p.map j) → ∀ f ∈ s, Irreducible (f.map j)) :
    ∃ q : MvPolynomial ι K, q ≠ 0 ∧ ∀ a, MvPolynomial.eval a q ≠ 0 →
      Irreducible (p.map (MvPolynomial.eval a)) →
        ∀ f ∈ s, Irreducible (f.map (MvPolynomial.eval a)) := by
  apply exists_principal_open_of_generic
  intro D hx
  by_cases hi : ∀ᶠ a in D.toFilter, Irreducible (p.map (MvPolynomial.eval a))
  · let j := (MvPolynomial.aeval (R := K) (germTuple D id)).toRingHom
    have hj : Function.Injective j := hx
    have hc (f : Polynomial (MvPolynomial ι K)) (n : ℕ) :
        (f.map j).coeff n = Germ.coeRingHom D.toFilter
          (fun a ↦ (f.map (MvPolynomial.eval a)).coeff n) := by
      simp only [j, coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        aeval_germTuple, id_eq]
    have hip : Irreducible (p.map j) := irreducible_of_eventually_irreducible _ _
      (hc p) p.natDegree (fun _ ↦ natDegree_map_le)
      (by rw [natDegree_map_eq_of_injective hj]; exact hp) hi
    have he : ∀ᶠ a in D.toFilter, ∀ f ∈ s, Irreducible (f.map (MvPolynomial.eval a)) :=
      (eventually_all_finite s.finite_toSet).mpr fun f hf ↦
        eventually_irreducible_of_coeff _ _ (hc f) f.natDegree (fun _ ↦ natDegree_map_le)
          (hgen _ j hj hip f hf)
    exact he.mono fun _ ha _ ↦ ha
  exact (Ultrafilter.eventually_not.mpr hi).mono fun _ hn h' ↦ (hn h').elim

end HilbertianFields
