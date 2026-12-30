/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.Pic0Congr
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.PicardZero

/-!
# Transport of principal degree-zero divisors

An equivalence of function fields over the constant field preserves the vanishing
of the degree-zero divisor class group.
-/

public section

namespace AlgebraicCurve.Pic0

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
variable (e : F ≃+* F') (he : ∀ a : K, e (algebraMap K F a) = algebraMap K F' a)
include e he

/-- Principality of all degree-zero divisors is preserved by transport of the function field. -/
theorem forall_isPrincipal_of_ringEquiv
    (h : ∀ D : Divisor K F, Divisor.degree D = 0 → D.IsPrincipal)
    (D' : Divisor K F') (hD' : Divisor.degree D' = 0) : D'.IsPrincipal := by
  let : Subsingleton (Pic0 K F) := subsingleton_of_forall_isPrincipal K F h
  let : Subsingleton (Pic0 K F') := (Pic0.congr e he).symm.injective.subsingleton
  let degreeZeroDivisor : Divisor.degZero (K := K) (F := F') :=
    ⟨D', Divisor.mem_degZero.mpr hD'⟩
  exact (mk_eq_zero_iff degreeZeroDivisor).mp (Subsingleton.elim _ _)

end AlgebraicCurve.Pic0
