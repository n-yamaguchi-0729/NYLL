/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Disjoint.GeneralPolynomial
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Disjoint.RootAction
public import Nyll.GaloisCohomology.HilbertianFields.Galois.Disjoint.Stability

/-!
# The generic symmetric extension is stable

The general monic polynomial has full symmetric Galois group over every
field. The calculation uses the fraction field of a polynomial ring in
independent roots, with the coefficient field embedded by Vieta's formula.
-/

@[expose] public section

namespace HilbertianFields.Symmetric

open Polynomial

variable {ι : Type*} [Fintype ι]

private theorem map_factorization {R B F E : Type*} [CommRing R] [CommRing B]
    [Field F] [Field E] [Algebra R B] [Algebra F E] [Algebra R F] [Algebra B E]
    [Algebra R E] [IsScalarTower R B E] [IsScalarTower R F E]
    {q : R[X]} (x : ι → B) (hq : q.map (algebraMap R B) = ∏ i, (X + C (x i))) :
    (q.map (algebraMap R F)).map (algebraMap F E) =
      ∏ i, (X - C (-(algebraMap B E) (x i))) := by
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq R F E, IsScalarTower.algebraMap_eq R B E,
    ← Polynomial.map_map, hq, Polynomial.map_prod]
  simp only [Polynomial.map_add, map_X, map_C, map_neg, sub_neg_eq_add]

attribute [local instance] renameAction

/-- The full permutation action on the roots over the coefficient field,
valid over every field of constants. -/
theorem generic_generalPolynomial_action (ι K : Type*) [Fintype ι] [Field K] :
    let p := genericPolynomial (generalPolynomial K (Fintype.card ι))
    p.Separable ∧ ∃ (d : Equiv.Perm ι ≃* p.Gal) (w : ι ≃ p.rootSet p.SplittingField),
      ∀ (σ : Equiv.Perm ι) (i : ι), w (σ i) = d σ • w i := by
  let A := MvPolynomial.symmetricSubalgebra ι K
  let B := MvPolynomial ι K
  let R := MvPolynomial (Fin (Fintype.card ι)) K
  let G := Equiv.Perm ι
  let e : R ≃+* A := (MvPolynomial.esymmAlgEquiv ι K rfl).toRingEquiv
  let : Algebra R B := (vietaMap ι K).toAlgebra
  have : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (vietaMap_injective ι K)
  have : IsGaloisGroup G A B := isGaloisGroup_symmetricSubalgebra ι K
  have : IsGaloisGroup G R B :=
    IsGaloisGroup.of_ringEquiv G A R B e.symm fun a =>
      congrArg (algebraMap A B) (e.apply_symm_apply a)
  let F := FractionRing R
  let E := FractionRing B
  let : Algebra F E := FractionRing.liftAlgebra R E
  let : MulSemiringAction G E := IsFractionRing.mulSemiringAction G B E
  have : IsGaloisGroup G F E := IsGaloisGroup.to_isFractionRing G R B F E
  have : IsGalois F E := IsGaloisGroup.isGalois G F E
  let r (i : ι) : E := -(algebraMap B E) (MvPolynomial.X i)
  have hr : Function.Injective r :=
    neg_injective.comp ((IsFractionRing.injective B E).comp MvPolynomial.X_injective)
  have hp := map_factorization (F := F) (E := E) (R := R) (B := B)
    (q := generalPolynomial K (Fintype.card ι)) MvPolynomial.X (map_vietaMap_generalPolynomial ι K)
  refine exists_equivariant_gal_of_prod r hr hp (IsGaloisGroup.mulEquivAlgEquiv G F E) ?_
  intro σ i
  rw [IsGaloisGroup.mulEquivAlgEquiv_apply_apply]
  unfold r
  rw [smul_neg, ← algebraMap.coe_smul']
  exact congrArg (fun b => -(algebraMap B E) b) (MvPolynomial.rename_X σ i)

/-- Over any field, the general monic polynomial of degree equal to the
cardinality of `ι` has full symmetric Galois group. -/
theorem generic_generalPolynomial_gal (ι K : Type*) [Fintype ι] [Field K] :
    let p := genericPolynomial (generalPolynomial K (Fintype.card ι))
    p.Separable ∧ Nonempty (p.Gal ≃* Equiv.Perm ι) := by
  obtain ⟨hs, e, _⟩ := generic_generalPolynomial_action ι K
  exact ⟨hs, ⟨e.symm⟩⟩

/-- The general monic polynomial of degree `n` has Galois group of order `n!`. -/
theorem card_generic_generalPolynomial (F : Type*) [Field F] (n : ℕ) :
    Nat.card (genericPolynomial (generalPolynomial F n)).Gal = n.factorial := by
  have he := (generic_generalPolynomial_gal (Fin n) F).2
  rw [Fintype.card_fin] at he
  obtain ⟨e⟩ := he
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]

/-- The order of the generic Galois group of the general monic polynomial
is unchanged by an arbitrary extension of the constants. -/
theorem generic_generalPolynomial_stable {K L : Type*} [Field K] [Field L] [Algebra K L] (n : ℕ) :
    Nat.card (genericPolynomial
      ((generalPolynomial K n).map (MvPolynomial.map (algebraMap K L)))).Gal =
        Nat.card (genericPolynomial (generalPolynomial K n)).Gal := by
  rw [map_generalPolynomial, card_generic_generalPolynomial, card_generic_generalPolynomial]

end HilbertianFields.Symmetric
