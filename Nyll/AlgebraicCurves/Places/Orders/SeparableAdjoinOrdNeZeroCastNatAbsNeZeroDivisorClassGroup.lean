/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Orders.SeparableAdjoinOrdNeZeroCastNatAbsNeZero

/-! # Separability at a tame order for divisor class groups -/

public section

namespace AlgebraicCurve.Place

/-- The tame-order separability criterion exported by the divisor class group interface. -/
alias isSeparable_adjoin_of_ord_ne_zero_of_cast_natAbs_ne_zero_divisorClassGroup :=
  isSeparable_adjoin_of_ord_ne_zero_of_cast_natAbs_ne_zero

end AlgebraicCurve.Place
