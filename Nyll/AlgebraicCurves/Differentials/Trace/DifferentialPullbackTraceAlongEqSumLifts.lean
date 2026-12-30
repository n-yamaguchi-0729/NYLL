/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Trace.Basic
public import Nyll.AlgebraicCurves.Differentials.Maps.DifferentialPullbackComp
public import Nyll.AlgebraicCurves.Differentials.Trace.Trace

/-! # Pulling a trace back to a splitting field -/

public section

namespace AlgebraicCurve.Differential

theorem pullbackAlong_traceAlong_eq_sum_lifts
    (K F F' E : Type*) [Field K] [Field F] [Field F'] [Field E]
    [Algebra K F] [Algebra K F'] [Algebra K E] [IsAlgClosed E]
    (φ : F →ₐ[K] F') (hfin : FiniteAlong K φ) (hsep : SeparableAlong K φ)
    (e : F →ₐ[K] E) (S : Finset (F' →ₐ[K] E)) (hS : ∀ σ : F' →ₐ[K] E, σ ∈ S ↔ σ.comp φ = e)
    (ω' : Ω[F'⁄K]) :
    Differential.pullbackAlong e (Differential.traceAlong φ ω') =
      ∑ σ ∈ S, Differential.pullbackAlong σ ω' := by
  classical
  let : Algebra F F' := algebraAlong φ
  let : Algebra F E := algebraAlong e
  have : IsScalarTower K F F' := isScalarTower_along φ
  have : IsScalarTower K F E := isScalarTower_along e
  have : Module.Finite F F' := hfin
  have : Algebra.IsSeparable F F' := hsep
  have scalar (u : F') : e (Algebra.trace F F' u) = ∑ σ ∈ S, σ u := by
    change algebraMap F E (Algebra.trace F F' u) = _
    rw [trace_eq_sum_embeddings E]
    refine Finset.sum_bij (fun τ _ => τ.restrictScalars K) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro τ _
      exact (hS _).mpr (AlgHom.ext fun x => τ.commutes x)
    · intro τ _ ν _ eq
      exact AlgHom.restrictScalars_injective K eq
    · intro σ hσ
      let τ : F' →ₐ[F] E :=
        { σ.toRingHom with commutes' := fun x => DFunLike.congr_fun ((hS σ).mp hσ) x }
      exact ⟨τ, Finset.mem_univ _, AlgHom.ext fun _ => rfl⟩
  induction ω' using induction_smul_map K F F' with
  | add u v hu hv => simp only [map_add, hu, hv, Finset.sum_add_distrib]
  | pure u ω =>
    change pullbackAlong e (traceAlong φ (u • pullbackAlong φ ω)) =
      ∑ σ ∈ S, pullbackAlong σ (u • pullbackAlong φ ω)
    rw [traceAlong_smul_pullbackAlong φ hsep, pullbackAlong_smul]
    change e (Algebra.trace F F' u) • pullbackAlong e ω = _
    rw [scalar, Finset.sum_smul]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [pullbackAlong_smul, ← pullbackAlong_comp, (hS σ).mp hσ]

end AlgebraicCurve.Differential
