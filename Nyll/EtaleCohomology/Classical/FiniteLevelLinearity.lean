/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Classical.FiniteLevelScalarApproximation
import Nyll.EtaleCohomology.Classical.AdicProjection

/-!
# Linearity of additive comparisons out of a finite coefficient level

An adic scalar can be replaced on either side by the same natural
number. On the target this only needs the exponent bound on the image.
-/

public section

universe u

open AlgebraicGeometry

namespace EtaleCohomology.Classical

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {n i : ℕ}
    {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M]

/-- Every additive comparison from cohomology with finite cyclic
coefficients respects the adic integer action. -/
theorem map_smul_finiteLevelCohomology (e : finiteLevelCohomology X ℓ n i →+ M)
    (a : ℤ_[ℓ]) (x : finiteLevelCohomology X ℓ n i) :
    e (a • x) = a • e x := by
  have hz : (ℓ : ℤ_[ℓ]) ^ (n + 1) • e x = 0 := by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← map_nsmul,
      finiteLevelCohomology_nsmul_eq_zero, map_zero]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp (a.appr_spec (n + 1))
  rw [finiteLevelCohomology_smul_eq_appr, map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[ℓ]]
  apply Eq.symm
  rw [← sub_eq_zero, ← sub_smul, hc, mul_comm, mul_smul, hz, smul_zero]

end EtaleCohomology.Classical
