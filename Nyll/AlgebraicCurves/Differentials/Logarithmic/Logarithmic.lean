/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.Places.Basic

public import Nyll.AlgebraicCurves.Differentials.Regular.Regular

/-!
# Logarithmic differentiation and the integral coefficient criterion
-/

@[expose] public section

open KaehlerDifferential

noncomputable section

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Logarithmic differential of a field element. -/
def dlog (K : Type*) [Field K] {F : Type*} [Field F] [Algebra K F] (f : F) :
    Ω[F⁄K] :=
  f⁻¹ • D K F f

private theorem dlog_eq {f : F} (hf : f ≠ 0) {η : Ω[F⁄K]}
    (e : D K F f = f • η) : dlog K f = η := by
  unfold dlog
  rw [e, inv_smul_smul₀ hf]

@[simp]
theorem dlog_zero : dlog K (0 : F) = 0 := by
  simp only [dlog, inv_zero, zero_smul]

@[simp]
theorem dlog_one : dlog K (1 : F) = 0 := by
  apply dlog_eq one_ne_zero
  rw [smul_zero, Derivation.map_one_eq_zero]

theorem dlog_mul {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) :
    dlog K (f * g) = dlog K f + dlog K g := by
  apply dlog_eq (mul_ne_zero hf hg)
  have cancel (x : F) (hx : x ≠ 0) : x • dlog K x = D K F x :=
    smul_inv_smul₀ hx _
  rw [Derivation.leibniz, smul_add, mul_smul f g (dlog K g), cancel g hg,
    mul_comm f g, mul_smul, cancel f hf, add_comm]

theorem dlog_pow (n : ℕ) {f : F} (hf : f ≠ 0) :
    dlog K (f ^ n) = n • dlog K f := by
  apply dlog_eq (pow_ne_zero n hf)
  cases n with
  | zero => rw [pow_zero, zero_smul, smul_zero, Derivation.map_one_eq_zero]
  | succ n =>
    have c : f ^ (n + 1) • dlog K f = f ^ n • D K F f := by
      rw [pow_succ, mul_smul, dlog, smul_inv_smul₀ hf]
    rw [Derivation.leibniz_pow, smul_comm (f ^ (n + 1)) (n + 1 : ℕ), c, Nat.add_sub_cancel]

theorem dlog_pow_char (ℓ : ℕ) [CharP F ℓ] {f : F} (hf : f ≠ 0) :
    dlog K (f ^ ℓ) = 0 := by
  rw [dlog_pow ℓ hf]
  simpa only [Nat.cast_smul_eq_nsmul] using
    (show (ℓ : F) • dlog K f = 0 by rw [CharP.cast_eq_zero, zero_smul])

section Regular
variable [∀ w : Place K F, w.DCoordGenerates] [Nontrivial Ω[F⁄K]]

theorem regular_iff_orders (ω : Ω[F⁄K]) :
    ω ∈ regularDifferentials K F ↔ ∀ v : Place K F, 0 ≤ v.ordDifferential ω := by
  rw [mem_regularDifferentials_iff]
  exact forall_congr' fun v =>
    (v.mem_regularFormImage ω).symm.trans (v.regularFormImage_iff_order ω)

/-- Regular differentials presented by nonnegative local orders. -/
def regularDifferentialsOfNonnegativeOrder (K F : Type*) [Field K] [Field F] [Algebra K F]
    [∀ w : Place K F, w.DCoordGenerates] [Nontrivial Ω[F⁄K]] : Submodule K Ω[F⁄K] :=
  (regularDifferentials K F).copy {ω | ∀ v : Place K F, 0 ≤ v.ordDifferential ω}
    (Set.ext fun ω => (regular_iff_orders ω).symm)

@[simp]
theorem mem_regularDifferentialsOfNonnegativeOrder_iff {ω : Ω[F⁄K]} :
    ω ∈ regularDifferentialsOfNonnegativeOrder K F
      ↔ ∀ v : Place K F, 0 ≤ v.ordDifferential ω :=
  Iff.rfl

end Regular
end AlgebraicCurve
end
