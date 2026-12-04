/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Topology.AbsoluteGaloisSolvableSlimness
public import Nyll.GaloisCohomology.FieldTheory.AbFaithfulness.HigherLocalFields
public import Nyll.ValuedFieldTheory.LocalField.HigherLocalField.Basic
public import Nyll.ValuedFieldTheory.Valuation.DiscreteValuationField.ArtinSchreierNonSurjective
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.FieldTheory.Galois.Profinite

/-!
# Slim solvable Galois quotients of higher local fields
-/

@[expose] public section

namespace AbFaithfulness

open ProCGroups.FiniteStepSolvableQuotients

universe u v

/-- A positive-dimensional higher local field satisfies the Artin--Schreier
condition needed for the field criterion, in positive characteristic. -/
theorem higherLocalField_exists_not_artinSchreier
    (n : ℕ) (K : Type u) [Field K]
    (hK : ValuationTheory.IsHigherLocalField.{u, v} n K) (hn : 0 < n)
    (hchar : ringChar K ≠ 0) :
    ∃ a : K, ∀ x : K, x ^ ringChar K - x ≠ a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  obtain ⟨D, _⟩ := hK
  exact D.toDVF.exists_not_pow_sub (ringChar K)
    ((CharP.char_is_prime_or_zero K (ringChar K)).resolve_right hchar).one_lt

/-- Positive-dimensional higher local fields have slim
finite-step solvable absolute Galois quotients. -/
theorem higherLocalField_finiteStepSolvable_slim
    (n : ℕ) (K : Type u) [Field K]
    (hK : ValuationTheory.IsHigherLocalField.{u, v} n K) (hn : 0 < n) :
    ∀ m : ℕ, 2 ≤ m →
      IsSlim (MaxSolvQuot Gal(AlgebraicClosure K/K) m) := by
  apply absoluteGalois_finiteStepSolvable_slim_of_roots_and_artinSchreier K
    ((higher_local_field_roots_and_abFaithful n K hK).2 hn)
  · intro L hL p hp _hne
    have : FiniteDimensional K L := hL
    exact (higher_local_field_roots_and_abFaithful n L
      (ValuationTheory.IsHigherLocalField.of_finiteExtension n K L hK)).1 p hp
  · exact higherLocalField_exists_not_artinSchreier n K hK hn

end AbFaithfulness
