/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Unramified.LocalRing
public import Nyll.SchemeTheory.RingTheory.Smooth.AlgebraFormallySmoothFormallySmoothFormallyUnramifiedAeval
import StacksFrontier.RingTheory.LocalRing.CotangentQuotient

/-! # A local coordinate when the differential module has rank one -/

namespace Algebra.FormallySmooth

open IsLocalRing Polynomial

universe u v

variable {A : Type u} {S : Type v} [CommRing A] [CommRing S] [IsLocalRing S] [Algebra A S]

private theorem unit_coordinate (e : Ω[S⁄A] ≃ₗ[S] S) :
    ∃ x : S, IsUnit (e (KaehlerDifferential.D A S x)) := by
  by_contra! bad
  have bound : (⊤ : Submodule S Ω[S⁄A]) ≤
      Submodule.comap e.toLinearMap (maximalIdeal S) := by
    rw [← KaehlerDifferential.span_range_derivation A S, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact (mem_maximalIdeal _).mpr (bad x)
  have mem : e (e.symm 1) ∈ maximalIdeal S := bound (Submodule.mem_top : e.symm 1 ∈ ⊤)
  rw [e.apply_symm_apply] at mem
  exact (mem_maximalIdeal _).mp mem isUnit_one

omit [IsLocalRing S] in
private theorem quotient_unramified (t : S)
    (basis : ∀ w : Ω[S⁄A], ∃! c : S, w = c • KaehlerDifferential.D A S t) :
    Algebra.FormallyUnramified A (S ⧸ Ideal.span {t}) := by
  let J := Ideal.span {t}
  let Q := S ⧸ J
  have ht : algebraMap S Q t = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self t)
  have zero (x : Q) : KaehlerDifferential.D A Q x = 0 := by
    obtain ⟨a, rfl⟩ := (show Function.Surjective (algebraMap S Q) from
      Ideal.Quotient.mk_surjective) x
    obtain ⟨c, eq, _⟩ := basis (KaehlerDifferential.D A S a)
    rw [← KaehlerDifferential.map_D A A S Q, eq, map_smul,
      KaehlerDifferential.map_D, ht, map_zero, smul_zero]
  apply (Algebra.formallyUnramified_iff A Q).mpr
  refine subsingleton_of_forall_eq 0 fun w => ?_
  have vanish : (⊤ : Submodule Q Ω[Q⁄A]) ≤ ⊥ := by
    rw [← KaehlerDifferential.span_range_derivation A Q, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact (Submodule.mem_bot Q).mpr (zero x)
  exact (Submodule.mem_bot Q).mp (vanish (Submodule.mem_top : w ∈ ⊤))

/-- Choose a parameter with invertible differential coordinate. Modulo the
parameter all relative differentials vanish, so the maximal ideal of the
quotient is extended from the base. -/
public theorem
  exists_formallyUnramified_aeval_and_maximalIdeal_eq_of_finrank_kaehlerDifferential_eq_one
    {A : Type u} {S : Type v} [CommRing A] [IsLocalRing A] [CommRing S] [IsLocalRing S]
    [Algebra A S] [IsLocalHom (algebraMap A S)] [Algebra.FormallySmooth A S] [Algebra.EssFiniteType
      A S]
    (hres : Function.Surjective (algebraMap A (ResidueField S)))
    (h1 : Module.finrank S Ω[S⁄A] = 1) :
    ∃ t : S, t ∈ maximalIdeal S ∧
      (Polynomial.aeval t : A[X] →ₐ[A] S).toRingHom.FormallySmooth ∧
      (Polynomial.aeval t : A[X] →ₐ[A] S).toRingHom.FormallyUnramified ∧
      maximalIdeal S = Ideal.span {t} ⊔ (maximalIdeal A).map (algebraMap A S) := by
  classical
  have : Module.Finite S Ω[S⁄A] := inferInstance
  have : Module.Free S Ω[S⁄A] := Module.free_of_flat_of_isLocalRing
  let e : Ω[S⁄A] ≃ₗ[S] S :=
    (Module.finBasisOfFinrankEq S Ω[S⁄A] h1).equivFun.trans (LinearEquiv.funUnique (Fin 1) S S)
  obtain ⟨x, hx⟩ := unit_coordinate e
  obtain ⟨a, ha⟩ := hres (residue S x)
  let t := x - algebraMap A S a
  have ht : t ∈ maximalIdeal S := by
    apply (IsLocalRing.residue_eq_zero_iff _).mp
    change residue S (x - algebraMap A S a) = 0
    rw [map_sub]
    change residue S x - algebraMap S (ResidueField S) (algebraMap A S a) = 0
    rw [← IsScalarTower.algebraMap_apply A S (ResidueField S), ha, sub_self]
  have unit : IsUnit (e (KaehlerDifferential.D A S t)) := by
    unfold t
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
    exact hx
  have basis (w : Ω[S⁄A]) : ∃! c : S, w = c • KaehlerDifferential.D A S t := by
    obtain ⟨u, hu⟩ := unit
    have solve (c : S) : w = c • KaehlerDifferential.D A S t ↔ e w * (↑u⁻¹ : S) = c := by
      rw [← e.injective.eq_iff, map_smul, smul_eq_mul, ← hu]
      constructor
      · intro hw
        rw [hw, mul_assoc, Units.mul_inv, mul_one]
      · rintro rfl
        rw [mul_assoc, Units.inv_mul, mul_one]
    exact ⟨_, (solve _).mpr rfl, fun c hc => ((solve c).mp hc).symm⟩
  obtain ⟨smooth, unram⟩ :=
    formallySmooth_and_formallyUnramified_aeval_of_existsUnique_smul_D_eq t basis
  refine ⟨t, ht, smooth, unram, ?_⟩
  let J := Ideal.span {t}
  let Q := S ⧸ J
  let q := Ideal.Quotient.mk J
  have onto : Function.Surjective q := Ideal.Quotient.mk_surjective
  have : IsLocalRing Q := isLocalRing_quotient_of_le_maximalIdeal J
    ((maximalIdeal S).span_singleton_le_iff_mem.mpr ht)
  have : IsLocalHom q := IsLocalHom.of_surjective q onto
  have : IsLocalHom (algebraMap A Q) := by
    change IsLocalHom (q.comp (algebraMap A S))
    infer_instance
  have : Algebra.EssFiniteType A Q :=
    Algebra.EssFiniteType.of_surjective (Ideal.Quotient.mkₐ A J) onto
  have : Algebra.FormallyUnramified A Q := quotient_unramified t basis
  have eq : ((maximalIdeal A).map (algebraMap A S)).map q = maximalIdeal Q := by
    rw [Ideal.map_map]
    exact Algebra.FormallyUnramified.map_maximalIdeal (R := A) (S := Q)
  have lifted := congrArg (Ideal.comap q) eq
  have ker : RingHom.ker q = J := Ideal.mk_ker
  rw [Ideal.comap_map_of_surjective' q onto, ker, maximalIdeal_comap q, sup_comm] at lifted
  exact lifted.symm

end Algebra.FormallySmooth
