module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

/-
NYLL credit covers local additions and compilation.
-/

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.JacobianVarieties.Pic0.NsmulMkEqZeroPrincipal

/-!
The order of a degree-zero divisor class divides a principal multiple.
-/

public section

section ProofImplementation

namespace JacobianVarieties.Pic0.Proofs.Pic0_addOrderOf_mk_dvd_of_isPrincipal

open AlgebraicCurve

theorem _root_.AlgebraicCurve.Pic0.addOrderOf_mk_dvd_of_isPrincipal {K F : Type*} [Field K]
    [Field F] [Algebra K F] (D : Divisor.degZero (K := K) (F := F)) (m : ℕ)
    (hD : Divisor.IsPrincipal (m • (D : Divisor K F))) : addOrderOf (Pic0.mk D) ∣ m := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero]
  exact AlgebraicCurve.Pic0.nsmul_mk_eq_zero_of_isPrincipal D m hD
end JacobianVarieties.Pic0.Proofs.Pic0_addOrderOf_mk_dvd_of_isPrincipal
end ProofImplementation
