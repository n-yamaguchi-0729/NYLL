/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.Valuation.RankOne
public import Mathlib.Topology.Algebra.Valued.WithVal
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import Mathlib.Analysis.Normed.Field.Dense
public import Mathlib.Tactic.Push

/-!
# Valuation Subring is Alg Closed completion of mul Archimedean value Group
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Valuations.Proofs
namespace ValuationSubring_isAlgClosed_completion_of_mulArchimedean_valueGroup

open MonoidWithZeroHom

namespace P2mR1W0kur

section Kurschak

variable {K : Type*} [Field K] (A : ValuationSubring K)

/-- The value group with zero of an Archimedean ambient group is Archimedean. -/
theorem mulArchimedean_valueGroup₀ {L Γ₀ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ₀]
    [MulArchimedean Γ₀] (v : Valuation L Γ₀) : MulArchimedean (ValueGroup₀ (.ofClass v)) := by
  have hg : MulArchimedean (valueGroup (.ofClass v)) := by
    constructor
    intro a b hb
    obtain ⟨n, hn⟩ := MulArchimedean.arch (a : Γ₀ˣ) (show (1 : Γ₀ˣ) < b from hb)
    refine ⟨n, ?_⟩
    change (a : Γ₀ˣ) ≤ ((b ^ n : valueGroup (.ofClass v)) : Γ₀ˣ)
    simpa only [Subgroup.coe_pow] using hn
  infer_instance

/-- The rank-one structure supplied by a nontrivial valuation with Archimedean value group. -/
@[reducible] noncomputable def rankOneOfMulArchimedean {L Γ₀ : Type*} [Field L]
    [LinearOrderedCommGroupWithZero Γ₀] [MulArchimedean Γ₀] (v : Valuation L Γ₀)
    [v.IsNontrivial] : v.RankOne :=
  ((Valuation.nonempty_rankOne_iff_mulArchimedean (v := v)).mpr
    (Eq.mp
      (congrArg (fun w : L →*₀ Γ₀ => MulArchimedean w.ValueGroup₀)
        (Valuation.ofClass_eq_toMonoidWithZeroHom v))
      (mulArchimedean_valueGroup₀ v))).some

/-- A proper valuation subring induces a nontrivial valuation. -/
theorem isNontrivial_valuation (hA : A ≠ ⊤) : A.valuation.IsNontrivial := by
  by_contra h
  exact hA ((ValuationSubring.eq_top_iff A).mpr h)

/-- The valuation on the associated valued field is nontrivial. -/
theorem isNontrivial_withVal (hA : A ≠ ⊤) :
    (Valued.v (R := WithVal A.valuation)).IsNontrivial := by
  rw [Valuation.isNontrivial_iff_exists_lt_one]
  obtain ⟨x, hx₀, hx₁⟩ := (Valuation.isNontrivial_iff_exists_lt_one _).mp
    (isNontrivial_valuation A hA)
  let e := (WithVal.equiv A.valuation).symm
  exact ⟨e x, (map_ne_zero e).mpr hx₀, hx₁⟩

/-- The extended valuation on the completion is nontrivial. -/
theorem isNontrivial_completion (hA : A ≠ ⊤) :
    (Valued.v (R := A.valuation.Completion)).IsNontrivial := by
  rw [Valuation.isNontrivial_iff_exists_lt_one]
  obtain ⟨x, hx₀, hx₁⟩ := (Valuation.isNontrivial_iff_exists_lt_one _).mp
    (isNontrivial_withVal A hA)
  exact ⟨(x : A.valuation.Completion), (map_ne_zero UniformSpace.Completion.coeRingHom).mpr hx₀,
    by simpa only [Valued.valuedCompletion_apply] using hx₁⟩

/-- A dense algebraically closed base gives an algebraically closed completion. -/
theorem isAlgClosed_completion [IsAlgClosed K] [CharZero K] [MulArchimedean A.ValueGroup]
    (hA : A ≠ ⊤) :
    IsAlgClosed A.valuation.Completion := by
  let := isNontrivial_completion A hA
  let : (Valued.v (R := A.valuation.Completion)).RankOne := rankOneOfMulArchimedean _
  let : NontriviallyNormedField A.valuation.Completion :=
    Valued.toNontriviallyNormedField A.valuation.Completion A.ValueGroup
  let e := (WithVal.equiv A.valuation).symm
  let f := UniformSpace.Completion.coeRingHom (α := WithVal A.valuation)
  let : Algebra K A.valuation.Completion := (f.comp e.toRingHom).toAlgebra
  let : CharZero A.valuation.Completion :=
    charZero_of_injective_ringHom (f.comp e.toRingHom).injective
  apply IsAlgClosed.of_denseRange (K := K)
  change DenseRange (((↑) : WithVal A.valuation → A.valuation.Completion) ∘ e)
  intro z
  rw [e.surjective.range_comp]
  exact UniformSpace.Completion.denseRange_coe z

end Kurschak

end P2mR1W0kur

/-- The completion of an algebraically closed field at a nontrivial rank-one valuation is
algebraically closed in characteristic zero. -/
theorem _root_.ValuationSubring.isAlgClosed_completion_of_mulArchimedean_valueGroup
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (A : ValuationSubring K) [MulArchimedean A.ValueGroup] (hA : A ≠ ⊤) :
    IsAlgClosed A.valuation.Completion :=
  P2mR1W0kur.isAlgClosed_completion A hA
end ValuationSubring_isAlgClosed_completion_of_mulArchimedean_valueGroup
end AlgebraicCurves.Valuations.Proofs
end ProofImplementation
