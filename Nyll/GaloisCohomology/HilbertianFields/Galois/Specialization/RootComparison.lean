/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Specialization.RootAction

/-!
# A criterion for matching Galois actions by representatives

An injection of the roots of a separable polynomial into the roots
of a nonzero polynomial of no larger degree must exhaust the roots.
This also detects separability and preservation of the degree.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial

variable {F K Ω : Type*} [Field F] [Field K] [Field Ω] [Algebra K Ω]

private theorem card_rootSet_le_card_roots (q : K[X]) (Ω : Type*) [Field Ω] [Algebra K Ω] :
    Fintype.card (q.rootSet Ω) ≤ (q.map (algebraMap K Ω)).roots.card := by
  classical
  simp only [rootSet_def, Finset.coe_sort_coe, Fintype.card_coe]
  exact Multiset.toFinset_card_le (q.map (algebraMap K Ω)).roots

/-- Comparing distinct root representatives and all permutations induced by
the ambient Galois group suffices for the full specialization conclusion. -/
theorem sameGaloisAction_of_representatives [Normal K Ω]
    {p : F[X]} {q : K[X]} (hp : p.Separable) (hq : q ≠ 0)
    (hd : q.natDegree ≤ p.natDegree) (r : p.rootSet p.SplittingField → Ω)
    (hi : Function.Injective r) (hr : ∀ x, aeval (r x) q = 0)
    (h₁ : ∀ σ : p.Gal, ∃ τ : Gal(Ω/K), ∀ x, τ (r x) = r (σ • x))
    (h₂ : ∀ τ : Gal(Ω/K), ∃ σ : p.Gal, ∀ x, τ (r x) = r (σ • x)) :
    q.natDegree = p.natDegree ∧ q.Separable ∧ SameGaloisAction p q := by
  let f : p.rootSet p.SplittingField → q.rootSet Ω := fun x ↦
    ⟨r x, mem_rootSet.mpr ⟨hq, hr x⟩⟩
  have hf : Function.Injective f := fun _ _ h ↦ hi (congrArg Subtype.val h)
  have hc := card_rootSet_eq_natDegree hp (SplittingField.splits p)
  have hle : p.natDegree ≤ Fintype.card (q.rootSet Ω) :=
    hc.symm.trans_le (Fintype.card_le_of_injective f hf)
  have hb := card_rootSet_le_card_roots q Ω
  have htop : (q.map (algebraMap K Ω)).roots.card ≤ q.natDegree := by
    rw [← natDegree_map (algebraMap K Ω) (p := q)]
    exact card_roots' _
  have hd' := le_antisymm hd (hle.trans (hb.trans htop))
  have hcard := le_antisymm (hb.trans htop) (hd.trans hle)
  have hs : (q.map (algebraMap K Ω)).Splits := by
    rw [splits_iff_card_roots, natDegree_map]
    exact le_antisymm htop (hcard.symm.trans_le hb)
  have : Fact (q.map (algebraMap K Ω)).Splits := ⟨hs⟩
  have hbij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf, hc.trans (hd'.symm.trans hcard.symm)⟩
  exact ⟨hd', (card_rootSet_eq_natDegree_iff_of_splits hq hs).mp hcard,
    SameGaloisAction.of_normal_extension (Equiv.ofBijective f hbij) h₁ h₂⟩

end HilbertianFields
