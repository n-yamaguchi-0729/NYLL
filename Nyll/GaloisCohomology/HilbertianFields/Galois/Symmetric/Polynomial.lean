/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Symmetric.Stabilizer

/-!
# Irreducible polynomials with full symmetric Galois group

A point stabilizer in a symmetric Galois group yields an irreducible
polynomial with the desired degree. The root bijection identifies the
natural action of the symmetric group with the action of the Galois
group in the splitting field.
-/

@[expose] public section

namespace HilbertianFields

open Polynomial

variable {K ι : Type*} [Field K]

namespace Symmetric

variable {E : Type*} [Field E] [Algebra K E]

/-- Transport the full permutation action on the roots in a normal
overfield to the polynomial's own splitting field. -/
theorem exists_equivariant_gal [Normal K E] (p : K[X])
    [Fact (p.map (algebraMap K E)).Splits] (e : Gal(E/K) ≃* Equiv.Perm ι)
    (r : ι ≃ p.rootSet E) (ha : ∀ (g : Gal(E/K)) (i : ι), g (r i).val = (r (e g i)).val) :
    ∃ (d : Equiv.Perm ι ≃* p.Gal) (w : ι ≃ p.rootSet p.SplittingField),
      ∀ (σ : Equiv.Perm ι) (i : ι), w (σ i) = d σ • w i := by
  have hi : Function.Injective (Gal.restrict p E) := by
    intro g h he
    apply e.injective
    apply Equiv.ext
    intro i
    apply r.injective
    apply Subtype.ext
    rw [← ha, ← ha, ← Gal.restrict_smul g (r i), ← Gal.restrict_smul h (r i), he]
  let d := MulEquiv.ofBijective (Gal.restrict p E) ⟨hi, Gal.restrict_surjective p E⟩
  let w := Gal.rootsEquivRootsAux p E
  refine ⟨e.symm.trans d, r.trans w.symm, fun σ i ↦ ?_⟩
  apply w.injective
  change w (w.symm (r (σ i))) = w (Gal.restrict p E (e.symm σ) • w.symm (r i))
  rw [w.apply_symm_apply]
  apply Subtype.ext
  change (r (σ i)).val = (Gal.restrict p E (e.symm σ) • r i).val
  rw [Gal.restrict_smul, ha, e.apply_symm_apply]

/-- A finite Galois extension with group the permutations of a nonempty
set gives an irreducible separable polynomial realizing the full
permutation action. -/
theorem exists_polynomial [FiniteDimensional K E] [IsGalois K E]
    [Nonempty ι] (e : Gal(E/K) ≃* Equiv.Perm ι) :
    ∃ p : K[X], p.Monic ∧ Irreducible p ∧ p.Separable ∧ p.natDegree = Nat.card ι ∧
      ∃ (d : Equiv.Perm ι ≃* p.Gal) (r : ι ≃ p.rootSet p.SplittingField),
        ∀ (σ : Equiv.Perm ι) (i : ι), r (σ i) = d σ • r i := by
  obtain ⟨x, r, ha⟩ := exists_equivariant_minpoly e
  have hi := IsGalois.integral K x
  have hs := IsGalois.separable K x
  have : Fact ((minpoly K x).map (algebraMap K E)).Splits := ⟨IsGalois.splits K x⟩
  refine ⟨minpoly K x, minpoly.monic hi, minpoly.irreducible hi, hs, ?_,
    exists_equivariant_gal _ e r ha⟩
  exact (card_rootSet_eq_natDegree hs (IsGalois.splits K x)).symm.trans
    (Nat.card_eq_fintype_card.symm.trans (Nat.card_congr r).symm)

end Symmetric

/-- Over any Hilbertian field there is a monic irreducible separable
polynomial of each positive degree with Galois group acting as all
permutations on its roots. Taking `ι = Fin n` gives the degree `n` case. -/
theorem IsHilbertian.exists_symmetric_polynomial (hK : IsHilbertian K)
    (ι : Type*) [Finite ι] [Nonempty ι] :
    ∃ p : K[X], p.Monic ∧ Irreducible p ∧ p.Separable ∧ p.natDegree = Nat.card ι ∧
      ∃ (d : Equiv.Perm ι ≃* p.Gal) (r : ι ≃ p.rootSet p.SplittingField),
        ∀ (σ : Equiv.Perm ι) (i : ι), r (σ i) = d σ • r i := by
  obtain ⟨L, hL, hGal, ⟨e⟩⟩ := hK.exists_symmetric_galoisExtension (SeparableClosure K) ι
  exact Symmetric.exists_polynomial e

end HilbertianFields
