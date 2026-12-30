/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Symmetric.Invariants
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# Symmetric groups over Hilbertian fields

Permutations of independent variables act faithfully on the polynomial
ring with the symmetric polynomials as their invariants. The elementary
symmetric functions freely generate the invariant ring in every
characteristic. Applying Hilbert specialization to the corresponding
extension of fraction fields realizes the full symmetric group.
-/

@[expose] public section

namespace HilbertianFields

open MvPolynomial

namespace Symmetric

variable (ι R : Type*) [CommSemiring R]

/-- The action of the symmetric group by permutation of the variables. -/
@[instance_reducible]
noncomputable def renameAction : MulSemiringAction (Equiv.Perm ι) (MvPolynomial ι R) where
  smul σ p := rename σ p
  one_smul p := rename_id_apply p
  mul_smul σ τ p := (rename_rename τ σ p).symm
  smul_zero σ := map_zero (rename σ)
  smul_one σ := map_one (rename σ)
  smul_add σ p q := map_add (rename σ) p q
  smul_mul σ p q := map_mul (rename σ) p q

attribute [local instance] renameAction

/-- Variable permutations act faithfully with fixed ring the symmetric
subalgebra, including when the set of variables is empty. -/
theorem isGaloisGroup_symmetricSubalgebra [Nontrivial R] :
    IsGaloisGroup (Equiv.Perm ι) (symmetricSubalgebra ι R) (MvPolynomial ι R) where
  faithful := by
    constructor
    intro σ τ h
    apply Equiv.ext
    intro i
    have hi : rename σ (X i : MvPolynomial ι R) = rename τ (X i) := h (X i)
    rw [rename_X, rename_X] at hi
    exact X_injective hi
  commutes := by
    constructor
    intro σ a p
    rw [Algebra.smul_def, Algebra.smul_def]
    change rename σ (a.val * p) = a.val * rename σ p
    rw [map_mul, (mem_symmetricSubalgebra _).mp a.property σ]
  isInvariant := ⟨fun b hb ↦ ⟨⟨b, hb⟩, rfl⟩⟩

end Symmetric

variable {K : Type*} [Field K]

/-- Fried–Jarden, Theorem 18.2.7(a). Every finite symmetric group occurs
as a Galois group over a Hilbertian field of arbitrary characteristic. -/
theorem IsHilbertian.exists_symmetric_galoisExtension (hK : IsHilbertian K)
    (Ω : Type*) [Field Ω] [Algebra K Ω] [IsSepClosed Ω] (ι : Type*) [Finite ι] :
    ∃ L : IntermediateField K Ω, FiniteDimensional K L ∧ IsGalois K L ∧
      Nonempty (Gal(L/K) ≃* Equiv.Perm ι) := by
  let := Fintype.ofFinite ι
  let := Symmetric.renameAction ι K
  have := Symmetric.isGaloisGroup_symmetricSubalgebra ι K
  exact hK.exists_galoisExtension_of_polynomial_invariants (Equiv.Perm ι) (MvPolynomial ι K)
    (esymmAlgEquiv ι K rfl).toRingEquiv Ω

end HilbertianFields
