/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Imperfect.Uchida

/-!
# Comparing the two definitions of Hilbertianity

In positive characteristic the polynomial `X^p - T` is generically
irreducible, but has no irreducible specialization over a perfect
field. Together with Uchida's theorem this characterizes fields over
which every Hilbert set is nonempty. See the notes to Fried–Jarden, §13.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial

variable {K ι : Type*} [Field K]

/-- A parameter cannot become a Frobenius power in the rational
function field. Integral closedness would supply a polynomial root,
which the partial derivative rules out. -/
theorem Imperfect.irreducible_frobenius_sub_parameter (K : Type*) [Field K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] (i : ι) :
    Irreducible ((X ^ p - C (MvPolynomial.X i : MvPolynomial ι K)).map
      (algebraMap _ (FractionRing (MvPolynomial ι K)))) := by
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
  apply irreducible_X_pow_sub_C_of_prime hp.out
  intro v hv
  have hi : IsIntegral (MvPolynomial ι K) (v ^ p) := by
    rw [hv]
    exact isIntegral_algebraMap
  obtain ⟨g, rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow hp.out.pos hi
  have hg : g ^ p = MvPolynomial.X i := by
    apply IsFractionRing.injective (MvPolynomial ι K) (FractionRing (MvPolynomial ι K))
    rw [map_pow, hv]
  have h := congrArg (MvPolynomial.pderiv i) hg
  rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
    CharP.cast_eq_zero _ p, zero_mul, zero_mul] at h
  exact zero_ne_one h

/-- The polynomial `X^p - T` witnesses the obstruction to inseparable
Hilbert irreducibility in perfect fields of positive characteristic. -/
theorem Imperfect.hilbertSet_frobenius_sub_parameter_eq_empty (K : Type*) [Field K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] [PerfectField K] (i : ι) :
    hilbertSet {X ^ p - C (MvPolynomial.X i : MvPolynomial ι K)} 1 = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro a ha
  have h := ha.2 _ (Finset.mem_singleton_self _)
  rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, MvPolynomial.eval_X] at h
  obtain ⟨b, hb⟩ := surjective_frobenius K p (a i)
  exact (irreducible_X_pow_sub_C_iff_of_prime hp.out).mp h b hb

/-- Unrestricted Hilbert irreducibility is equivalent to Hilbertianity
together with imperfection in positive characteristic. -/
theorem all_hilbertSets_nonempty_iff :
    (∀ (σ : Type) [Finite σ] (s : Finset (Polynomial (MvPolynomial σ K)))
      (q : MvPolynomial σ K), q ≠ 0 →
      (∀ f ∈ s, Irreducible (f.map (algebraMap _ (FractionRing (MvPolynomial σ K))))) →
      (hilbertSet s q).Nonempty) ↔
    IsHilbertian K ∧ (ringChar K ≠ 0 → ¬ PerfectField K) := by
  constructor
  · intro h
    refine ⟨fun σ _ s q hq hs ↦ h σ s q hq (fun f hf ↦ (hs f hf).1), ?_⟩
    intro hp hK
    have : Fact (ringChar K).Prime := ⟨(CharP.char_is_prime_or_zero K _).resolve_right hp⟩
    have he := h Unit {X ^ ringChar K - C (MvPolynomial.X ())} 1 one_ne_zero (by
      intro f hf
      rw [Finset.mem_singleton] at hf
      rw [hf]
      exact Imperfect.irreducible_frobenius_sub_parameter K (ringChar K) ())
    rw [Imperfect.hilbertSet_frobenius_sub_parameter_eq_empty] at he
    exact Set.not_nonempty_empty he
  · exact fun h _ _ _ _ ↦ h.1.hilbertSet_nonempty h.2

end HilbertianFields
