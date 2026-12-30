/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Homological.FiniteCyclic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Hom counts in both directions for a tame scalar line -/

public section

noncomputable section

open Representation
open scoped MonoidAlgebra

namespace JannsenWingberg

section LinearForms

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

private def invariantFormsEquivCoinvariants (ρ : Representation k G V) :
    {f : V →ₗ[k] k // ∀ g x, f (ρ g x) = f x} ≃ (ρ.Coinvariants →ₗ[k] k) where
  toFun f := Coinvariants.lift ρ f.val (fun g => LinearMap.ext (f.property g))
  invFun f := ⟨f.comp (Coinvariants.mk ρ), fun g x => congrArg f (Coinvariants.mk_self_apply ρ g x)⟩
  left_inv _ := Subtype.ext rfl
  right_inv f := by
    apply Coinvariants.hom_ext
    rfl

private theorem card_invariants_eq_card_invariantForms_cyclic
    [Finite G] [IsCyclic G] [FiniteDimensional k V] (ρ : Representation k G V) :
    Nat.card ρ.invariants = Nat.card {f : V →ₗ[k] k // ∀ g x, f (ρ g x) = f x} := by
  obtain ⟨s, hs⟩ := IsCyclic.exists_generator (α := G)
  let d : V →ₗ[k] V := ρ s - LinearMap.id
  have hK : ρ.invariants = d.ker := by
    ext x
    constructor
    · intro hx
      exact sub_eq_zero.mpr (hx s)
    · intro hx g
      have hfix : ρ s x = x := sub_eq_zero.mp (LinearMap.mem_ker.mp hx)
      obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.2 (hs g)
      change ρ (s ^ n) x = x
      induction n with
      | zero => rw [pow_zero, map_one, one_apply_eq_self]
      | succ n ih =>
        rw [pow_succ, map_mul]
        change ρ (s ^ n) (ρ s x) = x
        rw [hfix, ih]
  have hd : Module.finrank k ρ.invariants = Module.finrank k ρ.Coinvariants := by
    change Module.finrank k ρ.invariants = Module.finrank k (V ⧸ Coinvariants.ker ρ)
    rw [hK, FiniteCyclicGroup.coinvariantsKer_eq_range ρ s hs]
    have h₁ := d.finrank_range_add_finrank_ker
    have h₂ := Submodule.finrank_quotient_add_finrank d.range
    exact Nat.add_right_cancel ((add_comm _ _).trans (h₁.trans h₂.symm))
  have hf : Module.finrank k ρ.invariants = Module.finrank k (Module.Dual k ρ.Coinvariants) :=
    hd.trans Subspace.dual_finrank_eq.symm
  obtain ⟨l⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hf
  exact (Nat.card_congr l.toEquiv).trans (Nat.card_congr (invariantFormsEquivCoinvariants ρ).symm)

end LinearForms

section Inertia

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (I : Subgroup G) [I.Normal]

local notation "R" => ρ.comp I.subtype

private def inertiaInvariantsEquivCoinvariants [Fintype I] [Invertible (Fintype.card I : k)] :
    invariants (R) ≃ₗ[k] Coinvariants (R) := by
  let a := (averageMap (R)).codRestrict (invariants (R)) (averageMap_invariant (R))
  have ha (i : I) (x : V) : a ((R) i x) = a x := by
    apply Subtype.ext
    change averageMap (R) ((R) i x) = averageMap (R) x
    rw [averageMap, ← asAlgebraHom_single_one, ← mul_apply_eq_comp,
      ← map_mul, GroupAlgebra.mul_average_right]
  let l := Coinvariants.lift (R) a (fun i => LinearMap.ext (ha i))
  refine LinearEquiv.ofLinearMap ((Coinvariants.mk (R)).comp (invariants (R)).subtype) l ?_ ?_
  · apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective (R) y
    change Coinvariants.mk (R) (averageMap (R) x) = Coinvariants.mk (R) x
    simp only [averageMap, GroupAlgebra.average, map_smul, map_sum, LinearMap.smul_apply,
      LinearMap.sum_apply, MonoidAlgebra.of_apply, asAlgebraHom_single_one,
      Coinvariants.mk_self_apply, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul k, smul_smul, invOf_mul_self, one_smul]
  · apply LinearMap.ext
    intro x
    exact Subtype.ext (averageMap_id (R) x.val x.property)

private def invariantsEquivInertiaCoinvariantInvariants
    [Fintype I] [Invertible (Fintype.card I : k)] :
    ρ.invariants ≃ (quotientToCoinvariants ρ I).invariants := by
  let e := inertiaInvariantsEquivCoinvariants ρ I
  let Z := quotientToCoinvariants ρ I
  let q := QuotientGroup.mk' I
  let c (x : ρ.invariants) : invariants (R) := ⟨x.val, fun i => x.property i.val⟩
  have he (g : G) (x : invariants (R)) :
      Z (q g) (e x) = e (toInvariants ρ I g x) := rfl
  refine
    { toFun := fun x => ⟨e (c x), fun δ => ?_⟩
      invFun := fun x => ⟨(e.symm x.val).val, fun g => ?_⟩
      left_inv := fun x => by
        apply Subtype.ext
        change (e.symm (e (c x))).val = x.val
        exact congrArg (fun y : invariants (R) => y.val) (e.symm_apply_apply (c x))
      right_inv := fun x => by
        apply Subtype.ext
        change e (e.symm x.val) = x.val
        exact e.apply_symm_apply x.val }
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective I δ
    exact (he g (c x)).trans (congrArg e (Subtype.ext (x.property g)))
  · have h : toInvariants ρ I g (e.symm x.val) = e.symm x.val := by
      apply e.injective
      rw [← he, e.apply_symm_apply]
      exact x.property (q g)
    exact congrArg Subtype.val h

private def invariantFormsEquivInertiaCoinvariants :
    {f : V →ₗ[k] k // ∀ g x, f (ρ g x) = f x} ≃
      {f : Coinvariants (R) →ₗ[k] k // ∀ δ x, f (quotientToCoinvariants ρ I δ x) = f x} := by
  let q := QuotientGroup.mk' I
  let descend (f : {f : V →ₗ[k] k // ∀ g x, f (ρ g x) = f x}) :=
    Coinvariants.lift (R) f.val (fun i => LinearMap.ext (f.property i.val))
  refine
    { toFun := fun f => ⟨descend f, fun δ y => ?_⟩
      invFun := fun f => ⟨f.val.comp (Coinvariants.mk (R)), fun g y => by
        change f.val (Coinvariants.mk (R) (ρ g y)) = f.val (Coinvariants.mk (R) y)
        exact f.property (q g) (Coinvariants.mk (R) y)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun f => Subtype.ext (Coinvariants.hom_ext rfl) }
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective I δ
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective (R) y
  exact f.property g x

private theorem card_invariants_eq_card_invariantForms_of_cyclicQuotient
    [Finite G] [IsCyclic (G ⧸ I)] [FiniteDimensional k V] (hI : (Nat.card I : k) ≠ 0) :
    Nat.card ρ.invariants = Nat.card {f : V →ₗ[k] k // ∀ g x, f (ρ g x) = f x} := by
  let : Fintype I := Fintype.ofFinite I
  have h : (Fintype.card I : k) ≠ 0 := by rwa [← Nat.card_eq_fintype_card]
  let : Invertible (Fintype.card I : k) := invertibleOfNonzero h
  exact (Nat.card_congr (invariantsEquivInertiaCoinvariantInvariants ρ I)).trans
    ((card_invariants_eq_card_invariantForms_cyclic (quotientToCoinvariants ρ I)).trans
      (Nat.card_congr (invariantFormsEquivInertiaCoinvariants ρ I).symm))

end Inertia

section ScalarCharacter

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]

private def twistInverse (ρ : Representation k G V) (χ : G →* kˣ) : Representation k G V where
  toFun g := ((χ g : k)⁻¹) • ρ g
  map_one' := by rw [map_one, Units.val_one, inv_one, one_smul, map_one]
  map_mul' g h := by
    rw [map_mul, Units.val_mul, mul_inv_rev, map_mul, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_comm]

/-- When a normal subgroup has invertible order and cyclic quotient, equivariant
maps to a scalar character line and equivariant maps from that line have the same
cardinality. The latter maps are identified with the corresponding eigenvectors. -/
theorem card_cyclotomicLinearForms_eq_card_eigenvectors
    [Finite G] [FiniteDimensional k V] (ρ : Representation k G V) (χ : G →* kˣ)
    (I : Subgroup G) [I.Normal] [IsCyclic (G ⧸ I)] (hI : (Nat.card I : k) ≠ 0) :
    Nat.card {f : V →ₗ[k] k // ∀ g x, f (ρ g x) = (χ g : k) * f x} =
      Nat.card {x : V // ∀ g, ρ g x = (χ g : k) • x} := by
  let R := twistInverse ρ χ
  have h₁ (f : V →ₗ[k] k) :
      (∀ g x, f (R g x) = f x) ↔ ∀ g x, f (ρ g x) = (χ g : k) * f x := by
    constructor
    · intro h g x
      have he := h g x
      change f ((χ g : k)⁻¹ • ρ g x) = f x at he
      rw [map_smul, smul_eq_mul] at he
      exact (inv_mul_eq_iff_eq_mul₀ (Units.ne_zero (χ g))).mp he
    · intro h g x
      change f (((χ g : k)⁻¹) • ρ g x) = f x
      rw [map_smul, smul_eq_mul, h, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero (χ g)), one_mul]
  have h₂ (x : V) : x ∈ R.invariants ↔ ∀ g, ρ g x = (χ g : k) • x := by
    constructor
    · intro h g
      have he := congrArg (fun y : V => (χ g : k) • y) (h g)
      change (χ g : k) • ((χ g : k)⁻¹ • ρ g x) = (χ g : k) • x at he
      rwa [smul_smul, mul_inv_cancel₀ (Units.ne_zero (χ g)), one_smul] at he
    · intro h g
      change (χ g : k)⁻¹ • ρ g x = x
      rw [h g, smul_smul, inv_mul_cancel₀ (Units.ne_zero (χ g)), one_smul]
  exact (Nat.card_congr (Equiv.subtypeEquivRight h₁).symm).trans
    ((card_invariants_eq_card_invariantForms_of_cyclicQuotient R I hI).symm.trans
      (Nat.card_congr (Equiv.subtypeEquivRight h₂)))

end ScalarCharacter

end JannsenWingberg
end
