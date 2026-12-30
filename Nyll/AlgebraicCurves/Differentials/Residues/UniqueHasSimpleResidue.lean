module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.Differentials.Regular.Polar
public import Nyll.AlgebraicCurves.Differentials.Local.LocalGeometry
import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation

/-!
# Exists Unique has Simple Residue of has Simple Pole At
-/

public section

section ProofImplementation

namespace AlgebraicCurves.Differentials.Residues.Proofs
namespace ExistsUnique_hasSimpleResidue_of_hasSimplePoleAt

open AlgebraicCurve

namespace ResEx

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem main [IsAlgClosed K] [Algebra.EssFiniteType K F] [IsCurveOver K F]
    (v : Place K F) (ω : Ω[F⁄K]) (hω : v.HasSimplePoleAt ω) :
    ∃! a : K, v.HasSimpleResidue ω a := by
  have : v.DCoordGenerates := dCoordGenerates_of_isCurveOver v
  have : Nontrivial Ω[F⁄K] :=
    Module.nontrivial_of_finrank_eq_succ (IsCurveOver.finrank_kaehler (K := K) (F := F))
  let c := v.uniformizer * v.differentialCoeff ω
  have test (a : K) : v.HasSimpleResidue ω a ↔ v.HasValue c a := by
    constructor
    · rintro ⟨g, eq, value⟩
      unfold c
      rw [v.differentialCoeff_unique eq]
      exact value
    · exact fun h => ⟨_, (v.differentialCoeff_smul_dCoord ω).symm, h⟩
  have integral : c ∈ v.toValuationSubring := by
    obtain ⟨g, hg, eq⟩ := hω
    unfold c
    rw [v.differentialCoeff_unique eq]
    exact hg
  have rat := v.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed v)
  have value : v.HasValue c (v.evalAt c) := ⟨integral, (v.algebraMap_evalAt rat integral).symm⟩
  exact ⟨v.evalAt c, (test _).mpr value, fun a ha => ((test a).mp ha).unique value⟩

end ResEx

theorem _root_.AlgebraicCurve.existsUnique_hasSimpleResidue_of_hasSimplePoleAt
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]
    [AlgebraicCurve.IsCurveOver K F] [AlgebraicCurve.HasCanonicalDivisor (K := K) (F := F)]
    (v : AlgebraicCurve.Place K F) (ω : Ω[F⁄K]) (hω : v.HasSimplePoleAt ω) :
    ∃! a : K, v.HasSimpleResidue ω a :=
  ResEx.main v ω hω

end AlgebraicCurves.Differentials.Residues.Proofs.ExistsUnique_hasSimpleResidue_of_hasSimplePoleAt
end ProofImplementation
