/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.AdicCompletion.QuotientRingComparison
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Noetherian.Defs
public import StacksFrontier.RingTheory.AdicCompletion.KerEval
public import StacksFrontier.RingTheory.AdicCompletion.Units
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import StacksFrontier.AlgebraicGeometry.Variety.DimensionOne.Jacobson
import StacksFrontier.RingTheory.AdicCompletion.MapOfPowLe

/-!
# Adic Completion Local Ring
-/

@[expose] public section

open IsLocalRing

namespace AdicCompletion

variable {A : Type*} [CommRing A]

section Kernel

variable (I : Ideal A)

theorem evalₐ_algebraMap (n : ℕ) (a : A) :
    evalₐ I n (algebraMap A (AdicCompletion I A) a) = Ideal.Quotient.mk _ a := by
  exact (evalₐ I n).commutes a

theorem mem_ker_evalₐ_iff (n : ℕ) (x : AdicCompletion I A) :
    x ∈ RingHom.ker (evalₐ I n).toRingHom ↔ x ∈ LinearMap.ker (eval I A n) := by
  have h : (I ^ n • ⊤ : Ideal A) = I ^ n := by
    simpa only [smul_eq_mul] using Ideal.mul_top (I ^ n)
  let e := Ideal.quotientEquivAlgOfEq A h
  have hEval : e (eval I A n x) = evalₐ I n x :=
    factor_eval_eq_evalₐ I x h.le
  change evalₐ I n x = 0 ↔ eval I A n x = 0
  rw [← hEval]
  exact map_eq_zero_iff e e.injective

theorem exists_eq_algebraMap_add (hI : I.FG) (n : ℕ) (x : AdicCompletion I A) :
    ∃ a : A, ∃ y ∈ (I ^ n).map (algebraMap A (AdicCompletion I A)),
      x = algebraMap A (AdicCompletion I A) a + y := by
  obtain ⟨a, ha⟩ := exists_sub_mem_map_pow I hI n x
  exact ⟨a, x - algebraMap A _ a, ha, (add_sub_cancel (algebraMap A _ a) x).symm⟩

/-- Adding an element of the extended ideal to a unit preserves the unit condition. -/
theorem isUnit_add_of_mem_map (_hI : I.FG) {u x : AdicCompletion I A} (hu : IsUnit u)
    (hx : x ∈ I.map (algebraMap A (AdicCompletion I A))) : IsUnit (u + x) := by
  apply Ring.isUnit_add_of_isUnit_of_mem_jacobson hu
  rw [← Ideal.jacobson_bot]
  exact (isUnit_of_isUnit_evalOneₐ_and_isUnit_one_add_and_le_jacobson_bot I).2.2.2.1 hx

end Kernel

section Local

variable [IsLocalRing A]

theorem isUnit_of_isUnit_algebraMap {a : A}
    (h : IsUnit (algebraMap A (AdicCompletion (maximalIdeal A) A) a)) : IsUnit a := by
  apply isUnit_of_map_unit (IsLocalRing.residue A) a
  change IsUnit (Ideal.Quotient.mk (maximalIdeal A) a)
  have hu := h.map (evalOneₐ (maximalIdeal A)).toRingHom
  rwa [← RingHom.comp_apply, evalOneₐ_comp_algebraMap_eq_mk] at hu

variable [IsNoetherianRing A]

theorem maximalIdeal_fg : (maximalIdeal A).FG := (maximalIdeal A).fg_of_isNoetherianRing

instance instIsLocalRingMaximalIdeal : IsLocalRing (AdicCompletion (maximalIdeal A) A) :=
  isLocalRing_of_fg maximalIdeal_fg

theorem maximalIdeal_pow_eq_ker_evalₐ (n : ℕ) :
    maximalIdeal (AdicCompletion (maximalIdeal A) A) ^ n =
      RingHom.ker (RingHomClass.toRingHom (evalₐ (maximalIdeal A) n))
      := by
  rw [maximalIdeal_eq_map, ker_evalₐ _ maximalIdeal_fg]

theorem maximalIdeal_eq_ker_evalₐ_one :
    maximalIdeal (AdicCompletion (maximalIdeal A) A) =
      RingHom.ker (RingHomClass.toRingHom (evalₐ (maximalIdeal A) 1)) := by
  have h : (maximalIdeal A).map (algebraMap A (AdicCompletion (maximalIdeal A) A)) =
      RingHom.ker (RingHomClass.toRingHom (evalₐ (maximalIdeal A) 1)) := by
    simpa only [pow_one] using (ker_evalₐ (maximalIdeal A) maximalIdeal_fg 1).symm
  exact (maximalIdeal_eq_map (R := A)).trans h

theorem mem_maximalIdeal_iff (x : AdicCompletion (maximalIdeal A) A) :
    x ∈ maximalIdeal (AdicCompletion (maximalIdeal A) A) ↔ evalₐ (maximalIdeal A) 1 x = 0 := by
  exact (SetLike.ext_iff.mp (maximalIdeal_eq_ker_evalₐ_one (A := A)) x).trans RingHom.mem_ker

section Scalars

variable (k : Type*) [CommRing k] [Algebra k A]

/-- The equivalence between the completion and the original ring modulo the same maximal-ideal
power. -/
noncomputable def quotientMaximalIdealPowAlgEquiv (n : ℕ) :
    (AdicCompletion (maximalIdeal A) A ⧸ maximalIdeal (AdicCompletion (maximalIdeal A) A) ^ n)
      ≃ₐ[k] A ⧸ maximalIdeal A ^ n :=
  ((Ideal.quotientEquivAlgOfEq A (congrArg (fun J => J ^ n) (maximalIdeal_eq_map (R := A)))).trans
    (quotientPowAlgEquiv (maximalIdeal A) maximalIdeal_fg n)).restrictScalars k

theorem quotientMaximalIdealPowAlgEquiv_mk (n : ℕ) (x : AdicCompletion (maximalIdeal A) A) :
    quotientMaximalIdealPowAlgEquiv k n (Ideal.Quotient.mk _ x) = evalₐ (maximalIdeal A) n x := by
  rw [quotientMaximalIdealPowAlgEquiv, AlgEquiv.restrictScalars_apply, AlgEquiv.trans_apply,
    Ideal.quotientEquivAlgOfEq_mk, quotientPowAlgEquiv_mk]

theorem quotientMaximalIdealPowAlgEquiv_mk_algebraMap (n : ℕ) (a : A) :
    quotientMaximalIdealPowAlgEquiv k n (Ideal.Quotient.mk _ (algebraMap A _ a))
      = Ideal.Quotient.mk _ a := by
  exact (quotientMaximalIdealPowAlgEquiv_mk k n _).trans
    ((evalₐ (maximalIdeal A) n).commutes a)

end Scalars

end Local

section Transport

variable [IsLocalRing A] [IsNoetherianRing A]
variable {k : Type*} [CommRing k] [Algebra k A] {B : Type*} [CommRing B] [IsLocalRing B] [Algebra k
  B]
variable (Φ : AdicCompletion (maximalIdeal A) A ≃ₐ[k] B)

theorem maximalIdeal_eq_map_algEquiv :
    maximalIdeal B = (maximalIdeal A).map
      ((Φ : AdicCompletion (maximalIdeal A) A →+* B).comp
        (algebraMap A (AdicCompletion (maximalIdeal A) A))) := by
  rw [← Ideal.map_map, ← maximalIdeal_eq_map]
  exact (IsLocalRing.map_ringEquiv_maximalIdeal Φ.toRingEquiv).symm

theorem maximalIdeal_pow_eq_map_algEquiv (n : ℕ) :
    maximalIdeal B ^ n = (maximalIdeal A ^ n).map
      ((Φ : AdicCompletion (maximalIdeal A) A →+* B).comp
        (algebraMap A (AdicCompletion (maximalIdeal A) A))) := by
  exact (congrArg (fun J : Ideal B ↦ J ^ n) (maximalIdeal_eq_map_algEquiv Φ)).trans
    (Ideal.map_pow _ _ _).symm

theorem algEquiv_algebraMap_mem_maximalIdeal {a : A} (ha : a ∈ maximalIdeal A) :
    Φ (algebraMap A _ a) ∈ maximalIdeal B := by
  have hC : algebraMap A (AdicCompletion (maximalIdeal A) A) a ∈
      maximalIdeal (AdicCompletion (maximalIdeal A) A) :=
    (maximalIdeal_eq_map (R := A)).symm ▸ Ideal.mem_map_of_mem _ ha
  have hB := IsLocalRing.map_ringEquiv_maximalIdeal Φ.toRingEquiv
  exact hB ▸ Ideal.mem_map_of_mem Φ.toRingEquiv.toRingHom hC

/-- The quotient equivalence induced by an algebra equivalence with the maximal-ideal
completion. -/
noncomputable def quotientMaximalIdealPowAlgEquivOfAlgEquiv (n : ℕ) :
    (B ⧸ maximalIdeal B ^ n) ≃ₐ[k] A ⧸ maximalIdeal A ^ n :=
  (Ideal.quotientEquivAlg (maximalIdeal B ^ n)
    (maximalIdeal (AdicCompletion (maximalIdeal A) A) ^ n) Φ.symm (by
      rw [Ideal.map_pow]
      exact congrArg (fun J : Ideal (AdicCompletion (maximalIdeal A) A) ↦ J ^ n)
        (IsLocalRing.map_ringEquiv_maximalIdeal Φ.symm.toRingEquiv).symm)).trans
    (quotientMaximalIdealPowAlgEquiv k n)

theorem quotientMaximalIdealPowAlgEquivOfAlgEquiv_mk (n : ℕ) (a : A) :
    quotientMaximalIdealPowAlgEquivOfAlgEquiv Φ n (Ideal.Quotient.mk _ (Φ (algebraMap A _ a)))
      = Ideal.Quotient.mk _ a := by
  rw [quotientMaximalIdealPowAlgEquivOfAlgEquiv, AlgEquiv.trans_apply, Ideal.quotientEquivAlg_mk,
    AlgEquiv.symm_apply_apply]
  exact quotientMaximalIdealPowAlgEquiv_mk_algebraMap k n a

end Transport

end AdicCompletion

