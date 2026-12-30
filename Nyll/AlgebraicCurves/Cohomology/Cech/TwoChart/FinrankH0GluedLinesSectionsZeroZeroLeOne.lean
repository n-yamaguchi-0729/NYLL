/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.FinrankH0GluedLinesSections

/-! # Constant sections and the node weights -/

public section

open LaurentPolynomial Polynomial
open AlgebraicCurves.Cohomology.Cech.Proofs.GluedLinesH0NegativeTwist.GLH0Neg
universe u

namespace TwoChartCech

open Nodes

private theorem constant {k : Type u} [Field k] (p : Window k 0) :
    p.val = Polynomial.C (p.val.coeff 0) := by
  have b : p.val.degree < (1 : ℕ) := mem_degreeLT.mp p.property
  have small := (Polynomial.degree_lt_iff_coeff_zero _ _).mp b
  ext n
  cases n with
  | zero => rw [Polynomial.coeff_C_zero]
  | succ n => rw [Polynomial.coeff_C_succ, small _ (by omega)]

theorem finrank_H0_gluedLinesSections_zero_zero_le_one
    (k : Type u) [Field k] {s : ℕ} (hs : 0 < s) (a b lam : Fin s → kˣ) :
    Module.finrank k ↥(gluedLinesSections k a b lam 0 0).H0 ≤ 1 ∧
      (Module.finrank k ↥(gluedLinesSections k a b lam 0 0).H0 = 1 ↔ ∀ i j, lam i = lam j) := by
  let i₀ : Fin s := ⟨0, hs⟩
  let K := LinearMap.ker (conditions a b lam 0 0)
  let π : K →ₗ[k] Window k 0 := (LinearMap.snd k _ _).comp K.subtype
  have eval (p : Window k 0) (u : kˣ) : levalUnit k u (embed k 0 p) = p.val.coeff 0 := by
    rw [embed_apply, levalUnit_toLaurent]
    exact (congrArg (Polynomial.eval (u : k)) (constant p)).trans Polynomial.eval_C
  have relation (z : K) (i : Fin s) :
      z.val.1.val.coeff 0 = (lam i : k) * z.val.2.val.coeff 0 := by
    have h : levalUnit k (a i) (embed k 0 z.val.1) =
        (lam i : k) * levalUnit k (b i) (embed k 0 z.val.2) :=
      sub_eq_zero.mp (congrFun (LinearMap.mem_ker.mp z.property) i)
    rwa [eval, eval] at h
  have inj : Function.Injective π := by
    intro z w h
    change z.val.2 = w.val.2 at h
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) h)
    exact (constant z.val.1).trans ((congrArg Polynomial.C (by
      rw [relation z i₀, relation w i₀, h])).trans (constant w.val.1).symm)
  rw [← (H0ker a b lam 0 0).finrank_eq]
  have le := LinearMap.finrank_le_finrank_of_injective inj
  rw [(degreeLTEquiv k _).finrank_eq, Module.finrank_fin_fun] at le
  change Module.finrank k K ≤ 1 at le
  refine ⟨le, ?_⟩
  have one : (1 : k[X]) ∈ degreeLT k (0 + 1 : ℤ).toNat := by
    rw [mem_degreeLT, Polynomial.degree_one]
    exact_mod_cast (show 0 < (0 + 1 : ℤ).toNat by decide)
  let u : Window k 0 := ⟨1, one⟩
  have val : u.val.coeff 0 = 1 := AddMonoidAlgebra.coeff_one_zero
  constructor
  · intro rank i j
    have dims : Module.finrank k K = Module.finrank k (Window k 0) := by
      rw [(degreeLTEquiv k _).finrank_eq, Module.finrank_fin_fun]
      exact rank
    have surj : Function.Surjective π := by
      apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (K := k) (V := ↥K) (V₂ := Window k 0) (f := π) dims).mp
      exact inj
    obtain ⟨z, hz⟩ := surj u
    have h := (relation z i).symm.trans (relation z j)
    change z.val.2 = u at hz
    rw [hz, val, mul_one, mul_one] at h
    exact Units.ext h
  · intro eq
    apply le_antisymm le
    have mem : ((lam i₀ : k) • u, u) ∈ K := by
      apply LinearMap.mem_ker.mpr
      funext i
      change levalUnit k (a i) (embed k 0 ((lam i₀ : k) • u)) -
        (lam i : k) * levalUnit k (b i) (embed k 0 u) = 0
      rw [eval, eval]
      change ((lam i₀ : k) • u.val).coeff 0 - _ = _
      rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, eq i₀ i, sub_self]
    exact (Module.finrank_pos_iff_exists_ne_zero (R := k) (M := ↥K)).mpr
      ⟨⟨_, mem⟩, fun h => one_ne_zero (val.symm.trans (congrArg
        (fun x : K => x.val.2.val.coeff 0) h))⟩

end TwoChartCech
