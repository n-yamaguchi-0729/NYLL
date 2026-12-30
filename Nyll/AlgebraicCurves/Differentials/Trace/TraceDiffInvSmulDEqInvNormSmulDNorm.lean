/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Nyll.AlgebraicCurves.Differentials.Trace.Trace
public import Nyll.AlgebraicCurves.Differentials.Kaehler.AlgebraTraceInvMulDerivationEqInvNormMulDerivationNorm

/-! # The differential trace takes a logarithmic derivative to that of the norm -/

public section

namespace AlgebraicCurve

open KaehlerDifferential

/-- Two compatible functionals pair the differential trace with the field trace. -/
theorem traceDiff_pair {K F L : Type*} [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [Algebra.IsSeparable F L] (f : Ω[F⁄K] →ₗ[F] F) (g : Ω[L⁄K] →ₗ[L] L)
    (comm : ∀ ω, g (KaehlerDifferential.map K K F L ω) = algebraMap F L (f ω))
    (η : Ω[L⁄K]) :
    f (traceDiff K F L η) = Algebra.trace F L (g η) := by
  induction η using induction_smul_map K F L with
  | add x y hx hy => simp only [map_add, hx, hy]
  | pure a ω =>
    rw [traceDiff_apply, map_smul, map_smul, comm, smul_eq_mul, smul_eq_mul,
      mul_comm a, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem traceDiff_inv_smul_D_eq_inv_norm_smul_D_norm (K F F' : Type*) [Field
  K] [Field F] [Field F'] [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [Algebra.IsSeparable F F'] (h : F') : traceDiff K F F' (h⁻¹ • KaehlerDifferential.D K F' h) =
  (Algebra.norm F h)⁻¹ • KaehlerDifferential.D K F (Algebra.norm F h) := by
  have : Algebra.FormallyEtale F F' := Algebra.FormallyEtale.of_isSeparable F F'
  let bc := isBaseChange_of_formallyEtale K F F'
  by_contra different
  obtain ⟨f, one⟩ := Module.Projective.exists_dual_eq_one F (sub_ne_zero.mpr different)
  let g := bc.lift ((Algebra.linearMap F F').comp f)
  have comm (ω : Ω[F⁄K]) : g (KaehlerDifferential.map K K F F' ω) = algebraMap F F' (f ω) :=
    bc.lift_eq _ ω
  have compatible (a : F) : g.compDer (D K F') (algebraMap F F' a) =
      algebraMap F F' (f.compDer (D K F) a) := by
    change g (D K F' (algebraMap F F' a)) = _
    rw [← KaehlerDifferential.map_D K K F F']
    exact comm (D K F a)
  have norm := Algebra.trace_inv_mul_derivation_eq_inv_norm_mul_derivation_norm
    (f.compDer (D K F)) (g.compDer (D K F')) compatible h
  rw [map_sub, traceDiff_pair f g comm, LinearMap.map_smul, LinearMap.map_smul,
    smul_eq_mul, smul_eq_mul] at one
  exact one_ne_zero (one.symm.trans (sub_eq_zero.mpr norm))

end AlgebraicCurve
