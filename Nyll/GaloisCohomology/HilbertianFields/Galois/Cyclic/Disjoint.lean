/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Cyclic.Sequence

/-!
# Cyclic realizations disjoint from a finite extension

A member of a disjoint sequence can be chosen with parameter outside
any given finite set. The prescribed finite extension may be inseparable.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial IntermediateField ValuationTheory.DiscreteValuationField

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω]

/-- Realize a cyclic Kummer extension disjoint from the prescribed
finite extension, optionally avoiding finitely many parameters. -/
theorem IsHilbertian.exists_kummer_disjoint (hK : IsHilbertian K)
    (E : IntermediateField K Ω) [FiniteDimensional K E]
    {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (s : Finset K := ∅) :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ IsGalois K L ∧
      Nonempty (Gal(L/K) ≃* Multiplicative (ZMod n)) ∧ L.LinearDisjoint E ∧
      ∃ a ∉ s, ∃ x : L, x ^ n = algebraMap K L a ∧ K⟮x⟯ = ⊤ ∧
        minpoly K x = X ^ n - C a := by
  obtain ⟨a, L, ha, hL⟩ := hK.exists_kummer_sequence E hζ
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := (Set.infinite_range_of_injective ha).exists_notMem_finset s
  obtain ⟨hf, hg, he, hx, hl⟩ := hL i
  exact ⟨L i, hf, hg, he, hl.of_le_right le_sup_left, a i, hi, hx⟩

/-- Realize a cyclic Artin–Schreier extension disjoint from the prescribed
finite extension, optionally avoiding finitely many parameters. -/
theorem IsHilbertian.exists_artinSchreier_disjoint (hK : IsHilbertian K)
    (E : IntermediateField K Ω) [FiniteDimensional K E]
    (p : ℕ) [Fact p.Prime] [CharP K p] (s : Finset K := ∅) :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ IsGalois K L ∧
      Nonempty (Gal(L/K) ≃* Multiplicative (ZMod p)) ∧ L.LinearDisjoint E ∧
      ∃ a ∉ s, ∃ x : L, x ^ p - x = algebraMap K L a ∧ K⟮x⟯ = ⊤ ∧
        minpoly K x = artinSchreierPolynomial p a := by
  obtain ⟨a, L, ha, hL⟩ := hK.exists_artinSchreier_sequence E p
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := (Set.infinite_range_of_injective ha).exists_notMem_finset s
  obtain ⟨hf, hg, he, hx, hl⟩ := hL i
  exact ⟨L i, hf, hg, he, hl.of_le_right le_sup_left, a i, hi, hx⟩

end HilbertianFields
