/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences

/-! # Picard transport for a specified algebra map

Use the Picard functor for a tower, with the algebra structure determined
by the chosen map on function fields. -/

@[expose] public section

noncomputable section

namespace AlgebraicCurve

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

theorem Place.deg_restrictAlong_mul_inertiaDegAlong (φ : F →ₐ[K] F')
    (hφ : φ.toRingHom.IsIntegral) (w : Place K F') :
    (w.restrictAlong φ hφ).deg * w.inertiaDegAlong φ hφ = w.deg := by
  have eq := Divisor.degree_pushforwardAlong φ hφ (Finsupp.single w 1)
  rw [Divisor.pushforwardAlong_single, Divisor.degree_single, Divisor.degree_single,
    one_mul, one_mul, mul_comm] at eq
  exact_mod_cast eq

namespace Pic0

variable (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral)

section Pull
variable [HasPrincipalDivisors K F'] (hFI : FundamentalIdentityAlong K φ hφ)

/-- Pull back degree-zero divisors along the field map. -/
def pullbackAlongDegZeroHom :
    Divisor.degZero (K := K) (F := F) →+ Divisor.degZero (K := K) (F := F') :=
  let : Algebra F F' := algebraAlong φ
  have : IsScalarTower K F F' := isScalarTower_along φ
  have : Algebra.IsIntegral F F' := isIntegral_along φ hφ
  have : FundamentalIdentity K F F' := hFI
  pullbackDegZeroHom F'

@[simp] theorem coe_pullbackAlongDegZeroHom (D : Divisor.degZero (K := K) (F := F)) :
    (pullbackAlongDegZeroHom φ hφ hFI D : Divisor K F') =
      Divisor.pullbackAlong φ hφ (D : Divisor K F) := rfl

/-- Pullback on the degree-zero Picard group. -/
def pullbackAlongHom : Pic0 K F →+ Pic0 K F' :=
  descendDegreeMap (pullbackAlongDegZeroHom φ hφ hFI) fun _ h =>
    Divisor.isPrincipal_pullbackAlong φ hφ h

theorem pullbackAlongHom_mk (D : Divisor.degZero (K := K) (F := F)) :
    pullbackAlongHom φ hφ hFI (mk D) = mk (pullbackAlongDegZeroHom φ hφ hFI D) := rfl

end Pull

/-- Push forward degree-zero divisors along the field map. -/
def pushforwardAlongDegZero :
    Divisor.degZero (K := K) (F := F') →+ Divisor.degZero (K := K) (F := F) :=
  let : Algebra F F' := algebraAlong φ
  have : IsScalarTower K F F' := isScalarTower_along φ
  have : Algebra.IsIntegral F F' := isIntegral_along φ hφ
  pushforwardDegZeroHom F

@[simp] theorem coe_pushforwardAlongDegZero (D : Divisor.degZero (K := K) (F := F')) :
    (pushforwardAlongDegZero φ hφ D : Divisor K F) =
      Divisor.pushforwardAlong φ hφ (D : Divisor K F') := rfl

variable (hfin : FiniteAlong K φ) (hN : NormFormulaAlong K φ hfin)

/-- Pushforward on the degree-zero Picard group. -/
def pushforwardAlongHom : Pic0 K F' →+ Pic0 K F :=
  descendDegreeMap (pushforwardAlongDegZero φ hφ) fun _ h =>
    Divisor.isPrincipal_pushforwardAlong φ hφ hfin hN h

end Pic0

end AlgebraicCurve

end
