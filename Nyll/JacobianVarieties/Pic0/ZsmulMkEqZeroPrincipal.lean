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
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.PicardZero

/-!
A principal integer multiple of a divisor annihilates its degree-zero Picard class.
-/

public section

section ProofImplementation

namespace JacobianVarieties.Pic0.Proofs.Pic0_zsmul_mk_eq_zero_of_isPrincipal

open AlgebraicCurve

theorem _root_.AlgebraicCurve.Pic0.zsmul_mk_eq_zero_of_isPrincipal {K F : Type*} [Field K] [Field F]
    [Algebra K F] (D : Divisor.degZero (K := K) (F := F)) (m : ℤ)
    (hD : Divisor.IsPrincipal (m • (D : Divisor K F))) : m • Pic0.mk D = 0 := by
  let principalInDegreeZero := Divisor.principal.addSubgroupOf
    (Divisor.degZero (K := K) (F := F))
  let quotientMap := QuotientAddGroup.mk' principalInDegreeZero
  change m • quotientMap D = 0
  rw [← map_zsmul]
  exact (QuotientAddGroup.eq_zero_iff (m • D)).2
    (AddSubgroup.mem_addSubgroupOf.2 (Divisor.mem_principal.2 hD))
end JacobianVarieties.Pic0.Proofs.Pic0_zsmul_mk_eq_zero_of_isPrincipal
end ProofImplementation
