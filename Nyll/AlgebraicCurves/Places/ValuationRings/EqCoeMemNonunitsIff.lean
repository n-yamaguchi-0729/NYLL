/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Basic

import Nyll.ValuedFieldTheory.Valuation.Subring.Discrete.EqValuationSubringAtPrime

/-!
# Place eq of forall coe mem nonunits iff of is Dedekind Domain
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_eq_of_forall_coe_mem_nonunits_iff_of_isDedekindDomain

namespace Ws47
namespace U1

open IsLocalRing

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (A : Subalgebra K F)
  [IsDedekindDomain ↥A] [IsFractionRing ↥A F]
theorem mem_iff_exists (v : AlgebraicCurve.Place K F) (hv : ∀ a : ↥A, (a : F) ∈
  v.toValuationSubring) (x : F) :
    x ∈ v.toValuationSubring ↔
      ∃ a s : ↥A, (s : F) ∉ v.toValuationSubring.nonunits ∧ x * (s : F) = (a : F) := by
  obtain ⟨q, loc, center⟩ :=
    v.toValuationSubring.exists_eq_valuationSubringAtPrime_of_forall_algebraMap_mem
      (R := ↥A) hv v.ne_top'
  refine (SetLike.ext_iff.mp loc x).trans ((q.mem_valuationSubringAtPrime_iff x).trans ?_)
  exact exists_congr fun _ => exists_congr fun b => and_congr (center b).not Iff.rfl

end Ws47.U1

theorem _root_.AlgebraicCurve.Place.eq_of_forall_coe_mem_nonunits_iff_of_isDedekindDomain
    {K F : Type*} [Field K] [Field F] [Algebra K F] (A : Subalgebra K F)
    [IsDedekindDomain ↥A] [IsFractionRing ↥A F]
    (v v' : AlgebraicCurve.Place K F)
    (hv : ∀ a : ↥A, (a : F) ∈ v.toValuationSubring) (hv' : ∀ a : ↥A, (a : F) ∈
      v'.toValuationSubring)
    (h : ∀ a : ↥A, (a : F) ∈ v.toValuationSubring.nonunits ↔ (a : F) ∈
      v'.toValuationSubring.nonunits) :
    v = v' := by
  apply AlgebraicCurve.Place.ext
  obtain ⟨q, eq, center⟩ :=
    v.toValuationSubring.exists_eq_valuationSubringAtPrime_of_forall_algebraMap_mem
      (R := ↥A) hv v.ne_top'
  obtain ⟨q', eq', center'⟩ :=
    v'.toValuationSubring.exists_eq_valuationSubringAtPrime_of_forall_algebraMap_mem
      (R := ↥A) hv' v'.ne_top'
  have same : q.asIdeal = q'.asIdeal :=
    Ideal.ext fun a => (center a).trans ((h a).trans (center' a).symm)
  have points : q = q' := IsDedekindDomain.HeightOneSpectrum.ext same
  exact eq.trans ((congrArg (fun p : IsDedekindDomain.HeightOneSpectrum ↥A =>
    p.valuationSubringAtPrime F) points).trans eq'.symm)

end AlgebraicCurves.Places.Proofs.Place_eq_of_forall_coe_mem_nonunits_iff_of_isDedekindDomain
end ProofImplementation
