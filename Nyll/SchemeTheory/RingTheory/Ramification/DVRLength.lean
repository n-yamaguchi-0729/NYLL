/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.TensorProduct.Finite

public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.NoZeroSMulDivisors.Pi
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.Dimension.Torsion.Finite
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
import StacksFrontier.RingTheory.Length.ColengthAdditivity

/-!
# Change of torsion length under a lattice modification

Use colength additivity on the chain from a lattice multiplied by a uniformizer
to its saturation. Multiplication by the uniformizer transports that chain into
the modified ambient lattice.
-/

@[expose] public section

open scoped Pointwise TensorProduct

namespace AbelianVarieties.NOSProofs.DVRLatticeLength

universe u

namespace LatticeDrop

variable {R : Type u} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The part of the quotient by A represented by elements of B. -/
abbrev SQ (A B : Submodule R M) : Type _ := ↥B ⧸ (A.comap B.subtype)

theorem length_SQ_add (A B C : Submodule R M) (hAB : A ≤ B) (hBC : B ≤ C) :
    Module.length R (SQ A C) = Module.length R (SQ A B) + Module.length R (SQ B C) := by
  have chains := Module.length_quotient_range_comp (Submodule.inclusion hAB)
    (Submodule.inclusion hBC) (Submodule.inclusion_injective hBC)
  have composite : (Submodule.inclusion hBC).comp (Submodule.inclusion hAB) =
      Submodule.inclusion (hAB.trans hBC) := rfl
  rw [composite, Submodule.range_inclusion, Submodule.range_inclusion,
    Submodule.range_inclusion] at chains
  exact chains

private theorem lengthTransport {N : Type*} [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (inj : Function.Injective f) (P : Submodule R N) (B : Submodule R M) :
    Module.length R (SQ (P.comap f) B) = Module.length R (SQ P (B.map f)) := by
  let e := Submodule.equivMapOfInjective f inj B
  have rel : (P.comap f).comap B.subtype =
      (P.comap (B.map f).subtype).comap e.toLinearMap := rfl
  refine (Submodule.Quotient.equiv _ _ e ?_).length_eq
  rw [rel, Submodule.map_comap_eq_of_surjective e.surjective]

private theorem lengthImage (A B : Submodule R M) :
    Module.length R (SQ A B) = Module.length R (B.map A.mkQ) := by
  have eq := (LinearMap.quotKerEquivRange (A.mkQ.comp B.subtype)).length_eq
  rw [LinearMap.ker_comp, Submodule.ker_mkQ, LinearMap.range_comp, Submodule.range_subtype] at eq
  exact eq

variable [IsDomain R]

/-- Saturation in the ambient module. -/
def sat (P : Submodule R M) : Submodule R M :=
  Submodule.comap P.mkQ (Submodule.torsion R (M ⧸ P))

theorem mem_sat {P : Submodule R M} {x : M} : x ∈ sat P ↔ ∃ a : R, a ≠ 0 ∧ a • x ∈ P := by
  rw [sat, Submodule.mem_comap, Submodule.mem_torsion_iff]
  constructor
  · rintro ⟨⟨a,ha⟩, hz⟩
    refine ⟨a, nonZeroDivisors.ne_zero ha, (Submodule.Quotient.mk_eq_zero P).mp ?_⟩
    exact (map_smul P.mkQ a x).trans hz
  · rintro ⟨a,ha,hx⟩
    refine ⟨⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩, ?_⟩
    exact (map_smul P.mkQ a x).symm.trans ((Submodule.Quotient.mk_eq_zero P).mpr hx)

omit [IsDomain R] in
theorem le_sat (P : Submodule R M) : P ≤ sat P := by
  intro x hx
  change P.mkQ x ∈ Submodule.torsion R (M ⧸ P)
  rw [show P.mkQ x = 0 from (Submodule.Quotient.mk_eq_zero P).mpr hx]
  exact Submodule.zero_mem _

omit [IsDomain R] in
theorem length_torsion_quot_top (P : Submodule R M) :
    Module.length R (Submodule.torsion R (M ⧸ P)) = Module.length R (SQ P (sat P)) := by
  rw [lengthImage, sat, Submodule.map_comap_eq_of_surjective P.mkQ_surjective]

theorem length_torsion_quot (F P : Submodule R M) :
    Module.length R (Submodule.torsion R (↥F ⧸ P.comap F.subtype)) = Module.length R (SQ P (F ⊓ sat
        P)) := by
  rw [length_torsion_quot_top, lengthTransport F.subtype F.injective_subtype]
  have image : (sat (P.comap F.subtype)).map F.subtype = F ⊓ sat P := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      refine ⟨z.property, mem_sat.mpr ?_⟩
      exact (mem_sat (P := P.comap F.subtype) (x := z)).mp hz
    · intro hy
      exact ⟨⟨y,hy.1⟩, mem_sat.mpr ((mem_sat (P := P) (x := y)).mp hy.2), rfl⟩
  rw [image]

theorem sat_smul_eq (a : R) (ha : a ≠ 0) (P : Submodule R M) : sat (a • P) = sat P := by
  have le : a • P ≤ P := by
    rintro _ ⟨x,hx,rfl⟩
    exact P.smul_mem a hx
  apply le_antisymm
  · intro x hx
    obtain ⟨c,hc,mem⟩ := mem_sat.mp hx
    exact mem_sat.mpr ⟨c, hc, le mem⟩
  · intro x hx
    obtain ⟨c,hc,mem⟩ := mem_sat.mp hx
    exact mem_sat.mpr ⟨a * c, mul_ne_zero ha hc,
      (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨_, mem, (mul_smul a c x).symm⟩⟩

variable [NoZeroSMulDivisors R M]

theorem length_SQ_smul (a : R) (ha : a ≠ 0) (A B : Submodule R M) :
    Module.length R (SQ (a • A) (a • B)) = Module.length R (SQ A B) := by
  let f := DistribSMul.toLinearMap R M a
  have inj : Function.Injective f := smul_right_injective M ha
  have eq := lengthTransport f inj (A.map f) B
  rw [Submodule.comap_map_eq_of_injective inj] at eq
  exact eq.symm

omit [NoZeroSMulDivisors R M] in
theorem finrank_SQ_eq_zero [Module.Finite R M] [IsNoetherianRing R] (A B : Submodule R M) (hB : B ≤
    sat A) :
    Module.finrank R (SQ A B) = 0 := by
  apply Module.finrank_eq_zero_iff_isTorsion.mpr
  intro z
  obtain ⟨y,rfl⟩ := (A.comap B.subtype).mkQ_surjective z
  have hy : y ∈ sat (A.comap B.subtype) := by
    exact mem_sat.mpr ((mem_sat (P := A) (x := y.val)).mp (hB y.property))
  exact hy

omit [NoZeroSMulDivisors R M] in
theorem length_quot_smul_top_of_free {L : Type*} [AddCommGroup L] [Module R L] [Module.Free R L]
    [Module.Finite R L]
    (π : R) (hπ : (Ideal.span {π} : Ideal R).IsMaximal) :
    Module.length R (L ⧸ (π • (⊤ : Submodule R L))) = Module.finrank R L := by
  let I := (Ideal.span {π} : Ideal R)
  let k := R ⧸ I
  let : Field k := Ideal.Quotient.field I
  have onto : Function.Surjective (algebraMap R k) := Ideal.Quotient.mk_surjective
  rw [← Submodule.ideal_span_singleton_smul,
    ← (TensorProduct.quotTensorEquivQuotSMul L I).length_eq,
    Module.length_eq_of_surjective onto, Module.length_eq_finrank, Module.finrank_baseChange]

omit [NoZeroSMulDivisors R M] in
private theorem lengthFirstLayer (P : Submodule R M) [Module.Free R P] [Module.Finite R P]
    (π : R) (max : (Ideal.span {π} : Ideal R).IsMaximal) :
    Module.length R (SQ (π • P) P) = Module.finrank R P := by
  have rel : (π • P).comap P.subtype = π • (⊤ : Submodule R P) := by
    rw [← Submodule.ideal_span_singleton_smul, ← Submodule.ideal_span_singleton_smul]
    have eq := Submodule.comap_map_eq_of_injective P.injective_subtype
      ((Ideal.span {π} : Ideal R) • (⊤ : Submodule R P))
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype] at eq
    exact eq
  unfold SQ
  rw [rel]
  exact length_quot_smul_top_of_free π max

private theorem compare [Module.Finite R M] [IsDiscreteValuationRing R]
    (P F : Submodule R M) (π : R) (hπ : Irreducible π)
    (inside : ∀ y : M, π • y ∈ F) :
    Module.length R (Submodule.torsion R (M ⧸ P)) + Module.finrank R P ≤
      Module.length R (Submodule.torsion R (SQ ((π ^ 2) • P) F)) := by
  have : Module.Finite R P := Module.Finite.of_injective P.subtype P.injective_subtype
  have : Module.Free R P := Module.free_of_finite_type_torsion_free'
  have max : (Ideal.span {π} : Ideal R).IsMaximal :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ ▸
      IsLocalRing.maximalIdeal.isMaximal R
  have small : π • P ≤ P := by
    rintro _ ⟨x,hx,rfl⟩
    exact P.smul_mem π hx
  have into : π • sat P ≤ F ⊓ sat P := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨inside x, (sat P).smul_mem π hx⟩
  rw [length_torsion_quot_top, ← lengthFirstLayer P π max, add_comm,
    ← length_SQ_add _ _ _ small (le_sat P), length_torsion_quot,
    sat_smul_eq _ (pow_ne_zero 2 hπ.ne_zero), pow_two, mul_smul,
    ← length_SQ_smul π hπ.ne_zero (π • P) (sat P),
    lengthImage, lengthImage]
  have inc := Submodule.map_mono (f := (π • π • P).mkQ) into
  exact Module.length_le_of_injective (Submodule.inclusion inc) (Submodule.inclusion_injective inc)

omit [NoZeroSMulDivisors R M] in
theorem main [IsDiscreteValuationRing R]
    (π : R) (hπ : Irreducible π) (r n : ℕ)
    (N'' : Submodule R ((Fin r → R) × (Fin n → R)))
    (_hN : (Ideal.span {π ^ 2} : Ideal R) • N'' ≤ (⊤ : Submodule R (Fin r → R)).prod ((Ideal.span
        {π} : Ideal R) • (⊤ : Submodule R (Fin n → R)))) :
    Module.length R (Submodule.torsion R (((Fin r → R) × (Fin n → R)) ⧸ N'')) + Module.finrank R
        N'' ≤
      Module.length R (Submodule.torsion R
        (↥((⊤ : Submodule R (Fin r → R)).prod ((Ideal.span {π} : Ideal R) • (⊤ : Submodule R (Fin n
            → R)))) ⧸
          ((Ideal.span {π ^ 2} : Ideal R) • N'').comap ((⊤ : Submodule R (Fin r → R)).prod
            ((Ideal.span {π} : Ideal R) • (⊤ : Submodule R (Fin n → R)))).subtype)) := by
  let V := (Fin r → R) × (Fin n → R)
  have : NoZeroSMulDivisors R V := by
    apply noZeroSMulDivisors_iff_right_eq_zero_of_smul.mpr
    intro c hc x hx
    exact Prod.ext (smul_right_injective (Fin r → R) hc
      ((congrArg Prod.fst hx).trans (smul_zero c).symm))
      (smul_right_injective (Fin n → R) hc
        ((congrArg Prod.snd hx).trans (smul_zero c).symm))
  rw [Submodule.ideal_span_singleton_smul (π ^ 2)]
  apply compare N'' _ π hπ
  intro x
  exact ⟨Submodule.mem_top, Submodule.smul_mem_smul (Ideal.mem_span_singleton_self π)
    Submodule.mem_top⟩

end LatticeDrop

theorem _root_.IsDiscreteValuationRing.length_torsion_quotient_add_finrank_le_of_sq_smul_le_prod
    {R' : Type u} [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R']
    (π : R') (hπ : Irreducible π) (r n : ℕ)
    (N'' : Submodule R' ((Fin r → R') × (Fin n → R')))
    (hN : (Ideal.span {π ^ 2} : Ideal R') • N'' ≤ (⊤ : Submodule R' (Fin r → R')).prod ((Ideal.span
        {π} : Ideal R') • (⊤ : Submodule R' (Fin n → R')))) :
    Module.length R' (Submodule.torsion R' (((Fin r → R') × (Fin n → R')) ⧸ N'')) + Module.finrank
        R' N'' ≤
      Module.length R' (Submodule.torsion R'
        (↥((⊤ : Submodule R' (Fin r → R')).prod ((Ideal.span {π} : Ideal R') • (⊤ : Submodule R'
            (Fin n → R')))) ⧸
          ((Ideal.span {π ^ 2} : Ideal R') • N'').comap ((⊤ : Submodule R' (Fin r → R')).prod
            ((Ideal.span {π} : Ideal R') • (⊤ : Submodule R' (Fin n → R')))).subtype)) :=
  LatticeDrop.main π hπ r n N'' hN

end AbelianVarieties.NOSProofs.DVRLatticeLength
