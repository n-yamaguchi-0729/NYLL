/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Trace.Basic
public import Nyll.AlgebraicCurves.Differentials.Maps.DifferentialPullbackComp
public import Nyll.AlgebraicCurves.Differentials.Trace.Trace

/-! # Naturality of the trace of differentials under a field isomorphism -/

public section

namespace AlgebraicCurve.Differential

theorem pullbackAlong_traceAlong_eq_traceAlong_pullbackAlong_of_algEquiv
    {K F F' F₀ F₀' : Type*} [Field K] [Field F] [Field F'] [Field F₀] [Field F₀']
    [Algebra K F] [Algebra K F'] [Algebra K F₀] [Algebra K F₀']
    (φ' : F →ₐ[K] F') (φ : F₀ →ₐ[K] F₀') (θ : F ≃ₐ[K] F₀) (θ' : F' ≃ₐ[K] F₀')
    (hφ : ∀ x : F, θ' (φ' x) = φ (θ x)) (hsep : AlgebraicCurve.SeparableAlong K φ') (η : Ω[F'⁄K]) :
    AlgebraicCurve.Differential.pullbackAlong (θ : F →ₐ[K] F₀)
      (AlgebraicCurve.Differential.traceAlong φ' η) =
      AlgebraicCurve.Differential.traceAlong φ (AlgebraicCurve.Differential.pullbackAlong (θ' : F'
        →ₐ[K] F₀') η) := by
  let : Algebra F F' := algebraAlong φ'
  let : Algebra F₀ F₀' := algebraAlong φ
  have : IsScalarTower K F F' := isScalarTower_along φ'
  have : Algebra.IsSeparable F F' := hsep
  have square : θ'.toAlgHom.comp φ' = φ.comp θ.toAlgHom := AlgHom.ext hφ
  have ringSquare : (algebraMap F₀ F₀').comp θ.toRingEquiv.toRingHom =
      θ'.toRingEquiv.toRingHom.comp (algebraMap F F') :=
    RingHom.ext fun x => (hφ x).symm
  have sep : SeparableAlong K φ :=
    Algebra.IsSeparable.of_equiv_equiv θ.toRingEquiv θ'.toRingEquiv ringSquare
  induction η using induction_smul_map K F F' with
  | add u v hu hv => simp only [map_add, hu, hv]
  | pure a ω =>
    change pullbackAlong θ.toAlgHom (traceAlong φ' (a • pullbackAlong φ' ω)) =
      traceAlong φ (pullbackAlong θ'.toAlgHom (a • pullbackAlong φ' ω))
    rw [traceAlong_smul_pullbackAlong φ' hsep, pullbackAlong_smul, pullbackAlong_smul,
      ← pullbackAlong_comp, square, pullbackAlong_comp, traceAlong_smul_pullbackAlong φ sep]
    have transport : θ (Algebra.trace F F' a) = Algebra.trace F₀ F₀' (θ' a) := by
      rw [Algebra.trace_eq_of_equiv_equiv θ.toRingEquiv θ'.toRingEquiv ringSquare]
      exact θ.toRingEquiv.apply_symm_apply _
    exact congrArg (fun b : F₀ => b • pullbackAlong θ.toAlgHom ω) transport

end AlgebraicCurve.Differential
