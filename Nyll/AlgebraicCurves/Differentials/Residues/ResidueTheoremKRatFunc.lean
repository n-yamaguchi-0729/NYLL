/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module


public import Nyll.AlgebraicCurves.Differentials.Residues.ResidueTheoremRatFuncPerfectField
public import Nyll.AlgebraicCurves.Differentials.Residues.ResidueTheoremResidueTheoremK
public import Nyll.AlgebraicCurves.Differentials.Residues.Construction
public import Nyll.AlgebraicCurves.FunctionFields.Rational.InstIsCurveOverRatFunc
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Residues.Basic

/-!
# The residue theorem over an algebraically closed rational-function field

The perfect-field theorem supplies the residue sum for the canonical family. Uniqueness of
normalized local residue data over an algebraically closed field gives the theorem for every
residue family.
-/

@[expose] public section

open _root_.AlgebraicCurve
open AlgebraicCurves.Differentials.Residues.Proofs

theorem _root_.AlgebraicCurve.residueTheoremK_ratFunc_of_isAlgClosed
    (K : Type*) [Field K] [IsAlgClosed K]
    [AlgebraicCurve.HasCanonicalLocalResidueKStar K (RatFunc K)]
    [AlgebraicCurve.HasCanonicalDivisor (K := K) (F := RatFunc K)]
    [∀ v : AlgebraicCurve.Place K (RatFunc K), v.DCoordGenerates] :
    AlgebraicCurve.ResidueTheoremK K (RatFunc K) := by
  classical
  have : IsCurveOver K (RatFunc K) := instIsCurveOverRatFunc K
  have : Nontrivial Ω[(RatFunc K)⁄K] := IsCurveOver.instNontrivialKaehler
  have : ∀ v : Place K (RatFunc K), v.FiniteResidue :=
    fun v => ⟨IsCurveOver.finiteResidue v⟩
  let : HasCanonicalLocalResidueKStar K (RatFunc K) :=
    instHasCanonicalLocalResidueKStar
  exact ResidueTheoremK_of_isAlgClosed.AlgebraicCurve.residueTheoremK_of_residueTheorem_isAlgClosed
    (by
      intro _
      exact residueTheorem_ratFunc_of_perfectField K)
