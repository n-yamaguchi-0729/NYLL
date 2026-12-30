/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.Algebra.Monoid
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Schemes.Sections.SumAppLEMulAppLENeZeroEqZero

/-! # A finite family of regular functions separating complex points -/

@[expose] public section

open CategoryTheory NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry

private theorem stablePairing {n : ℕ} (z : Fin n → ℂ × ℂ)
    (hz : ∑ i, (z i).1 * (z i).2 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : Fin n → ℂ × ℂ,
      (∀ i, ‖(w i).1 - (z i).1‖ < δ) → (∀ i, ‖(w i).2 - (z i).2‖ < δ) →
      ∑ i, (w i).1 * (w i).2 ≠ 0 := by
  let q (p : Fin n → ℂ × ℂ) := ∑ i, (p i).1 * (p i).2
  have cont : Continuous q := continuous_finsetSum _ fun i _ =>
    (continuous_apply i).fst.mul (continuous_apply i).snd
  obtain ⟨δ, pos, bound⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x := z))
    (dist (q z) 0) (dist_pos.mpr hz)
  refine ⟨δ, pos, fun w left right zero => ?_⟩
  have near : dist w z < δ := (dist_pi_lt_iff pos).mpr fun i => by
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm]
    exact ⟨left i, right i⟩
  have bad := bound near
  rw [show q w = 0 from zero, dist_comm] at bad
  exact (lt_irrefl _ bad)

theorem exists_finset_forall_norm_appLE_sub_lt_imp_false_of_ne_of_isSeparated
    {G : Scheme.{0}} {f : G ⟶ Spec (CommRingCat.of ℂ)} [IsSeparated f]
    (x y : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (hxy : x ≠ y) :
    ∃ (U V : G.Opens) (hx : ⊤ ≤ x.val ⁻¹ᵁ U) (hy : ⊤ ≤ y.val ⁻¹ᵁ V)
      (fsU : Finset (Γ(G, U))) (fsV : Finset (Γ(G, V))) (ε : ℝ), 0 < ε ∧
      ∀ (P : SchemeHomOver (𝟙 (Spec (CommRingCat.of ℂ))) f) (hPU : ⊤ ≤ P.val ⁻¹ᵁ U) (hPV : ⊤ ≤ P.val
        ⁻¹ᵁ V),
        (∀ φ ∈ fsU, ‖(Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.val.appLE U ⊤ hPU) φ) -
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((x.val.appLE U ⊤ hx) φ)‖ < ε) →
        (∀ ψ ∈ fsV, ‖(Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((P.val.appLE V ⊤ hPV) ψ) -
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ((y.val.appLE V ⊤ hy) ψ)‖ < ε) → False := by
  classical
  obtain ⟨U, V, hx, hy, n, a, b, hne, hzero⟩ :=
    AlgebraicGeometry.exists_sum_appLE_mul_appLE_ne_zero_and_forall_eq_zero_of_ne_of_isSeparated x
    y hxy
  let value {W : G.Opens} (p : SchemeHomOver (𝟙 (Spec (.of ℂ))) f)
      (h : ⊤ ≤ p.val ⁻¹ᵁ W) (s : Γ(G, W)) :=
    (Scheme.ΓSpecIso (.of ℂ)).hom ((p.val.appLE W ⊤ h) s)
  obtain ⟨δ, pos, test⟩ := stablePairing
    (fun i : Fin n => (value x hx (a i), value y hy (b i))) hne
  refine ⟨U, V, hx, hy, Finset.univ.image a, Finset.univ.image b, δ, pos, ?_⟩
  intro P hu hv left right
  exact test (fun i => (value P hu (a i), value P hv (b i)))
    (fun i => left _ (Finset.mem_image_of_mem a (Finset.mem_univ i)))
    (fun i => right _ (Finset.mem_image_of_mem b (Finset.mem_univ i))) (hzero P hu hv)

end AlgebraicGeometry
