/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Disjoint.GenericSymmetric
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Disjoint.Realization

/-!
# Disjoint symmetric extensions of Hilbertian fields

The stable generic symmetric extension yields a realization disjoint
from any prescribed finite extension. It can be used successively for
a sequence of symmetric groups of arbitrary orders.
-/

@[expose] public section

namespace HilbertianFields

open HilbertianFields.Symmetric

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω]

/-- Any finite symmetric group occurs over a Hilbertian field as the Galois
group of an extension linearly disjoint from a given finite extension. -/
theorem IsHilbertian.exists_symmetric_galoisExtension_disjoint (hK : IsHilbertian K)
    (E : IntermediateField K Ω) [FiniteDimensional K E] (ι : Type*) [Finite ι] :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ IsGalois K L ∧
      Nonempty (Gal(L/K) ≃* Equiv.Perm ι) ∧ L.LinearDisjoint E := by
  let := Fintype.ofFinite ι
  obtain ⟨hs, ⟨e⟩⟩ := generic_generalPolynomial_gal ι K
  obtain ⟨L, hf, hg, ⟨d⟩, hl⟩ := hK.exists_galoisExtension_disjoint_of_stable E
    (generalPolynomial K (Fintype.card ι)) hs (generic_generalPolynomial_stable _)
  exact ⟨L, hf, hg, ⟨d.trans e⟩, hl⟩

/-- A sequence of finite symmetric groups, possibly of different orders,
can be realized simultaneously with each term linearly disjoint from
the compositum of the earlier ones and the initial extension. -/
theorem IsHilbertian.exists_linearlyDisjoint_symmetric_family (hK : IsHilbertian K)
    (E : IntermediateField K Ω) [FiniteDimensional K E] (ι : ℕ → Type*) [∀ n, Finite (ι n)] :
    ∃ L : ℕ → IntermediateField K Ω, ∀ n, FiniteDimensional K (L n) ∧ IsGalois K (L n) ∧
      Nonempty (Gal((L n)/K) ≃* Equiv.Perm (ι n)) ∧
        (L n).LinearDisjoint ↥(E ⊔ ⨆ j < n, L j) := by
  let P (n : ℕ) (L : IntermediateField K Ω) :=
    IsGalois K L ∧ Nonempty (Gal(L/K) ≃* Equiv.Perm (ι n))
  have h (n : ℕ) (F : IntermediateField K Ω) [FiniteDimensional K F] :
      ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ P n L ∧ L.LinearDisjoint F := by
    obtain ⟨L, hf, hg, he, hd⟩ := hK.exists_symmetric_galoisExtension_disjoint F (ι n)
    exact ⟨L, hf, ⟨hg, he⟩, hd⟩
  obtain ⟨L, hL⟩ := exists_linearlyDisjoint_sequence E P h
  exact ⟨L, fun n => ⟨(hL n).1, (hL n).2.1.1, (hL n).2.1.2, (hL n).2.2⟩⟩

/-- Fried–Jarden, Corollary 18.2.7(a). A Hilbertian field has a linearly
disjoint sequence of Galois extensions with a given finite symmetric group,
also disjoint from any prescribed finite extension. -/
theorem IsHilbertian.exists_linearlyDisjoint_symmetric_sequence (hK : IsHilbertian K)
    (E : IntermediateField K Ω) [FiniteDimensional K E] (ι : Type*) [Finite ι] :
    ∃ L : ℕ → IntermediateField K Ω, ∀ n, FiniteDimensional K (L n) ∧ IsGalois K (L n) ∧
      Nonempty (Gal((L n)/K) ≃* Equiv.Perm ι) ∧
        (L n).LinearDisjoint ↥(E ⊔ ⨆ j < n, L j) :=
  hK.exists_linearlyDisjoint_symmetric_family E (fun _ => ι)

end HilbertianFields
