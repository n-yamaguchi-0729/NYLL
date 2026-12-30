/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Analysis.Polynomial.Basic
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.SchemeTheory.Modules.Tensor.TensorPowers
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentation
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.OModulePresheafEulerChar
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.SheafEulerPolynomialTensorTensorPowEq
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjSpaceSubsingletonHSuccTwist
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Projective.ProjPresentationLinearMapSectionsTensorPowTwistObj
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.EquivModulesOrderEmbedding
public import Nyll.AlgebraicCurves.Cohomology.Cech.ProjectiveSpace.ModulesProjPresentationMulPowLeCechFinrankZeroTensorPow
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.EquivModulesIso
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Tensor.InvertibleTensor
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Coherent.CoherentModules
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Coherent.QuasicoherentModules

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.ProjSpacePolynomialNatDegreeLeEulerCharTwistStdCoverPullbackEq

/-! # Positivity from asymptotic growth of sections -/

public section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry

open Scheme.Modules (toOModulePresheaf)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace OModulePresheaf

theorem eulerNumber_of_vanishing {k : Type u} [Field k] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} (F : OModulePresheaf f) (K : X.OrderedAffineCover)
    (zero : ∀ i, Subsingleton (F.HSucc K i)) :
    F.eulerChar K = (F.cechFinrank K 0 : ℤ) := by
  have vanish (i : ℕ) (h : 1 ≤ i) : F.cechFinrank K i = 0 := by
    cases i with
    | zero => exact (Nat.not_succ_le_zero 0 h).elim
    | succ n =>
      have := zero n
      rw [cechFinrank_succ]
      exact Module.finrank_zero_of_subsingleton
  let n := Fintype.card K.ι
  have eq := alternatingRankSum_stable vanish (Nat.succ_pos n)
  refine (F.eulerChar_eq_sum_range_of_card_le K (Nat.le_succ n)).trans (eq.symm.trans ?_)
  simp only [alternatingRankSum, Finset.sum_range_one, pow_zero, one_mul]

end OModulePresheaf

namespace Scheme.Modules.FiniteBySections

open Filter OModulePresheaf

/-- An eventual lower bound on the values is a lower bound on the coefficient at the
degree bound, including degree zero. -/
private theorem coeff_bound {p : Polynomial ℚ} {d : ℕ} (bound : p.natDegree ≤ d)
    {c : ℚ} (growth : ∀ᶠ m : ℕ in atTop, c * (m : ℚ) ^ d ≤ p.eval (m : ℚ)) :
    c ≤ p.coeff d := by
  let q := p - Polynomial.C c * Polynomial.X ^ d
  by_contra! bad
  have neg : q.coeff d < 0 := by
    simp only [q, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self,
      mul_one]
    exact sub_neg.mpr bad
  have deg : q.natDegree = d :=
    le_antisymm ((Polynomial.natDegree_sub_le _ _).trans
      (max_le bound ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le d))))
      (Polynomial.le_natDegree_of_ne_zero neg.ne)
  have lead : q.leadingCoeff < 0 := by rw [Polynomial.leadingCoeff, deg]; exact neg
  have negative := q.isEquivalent_atTop_lead.eventually_neg
    ((eventually_gt_atTop (0 : ℚ)).mono fun x hx =>
      mul_neg_of_neg_of_pos lead (pow_pos hx q.natDegree))
  have casts : Tendsto (fun m : ℕ => (m : ℚ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨m, low, high⟩ := (growth.and (casts.eventually negative)).exists
  change q.eval (m : ℚ) < 0 at high
  simp only [q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X] at high
  exact (not_lt_of_ge (sub_nonneg.mpr low)) high

private theorem eventually_rank {k : Type u} [Field k] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of k)} [IsProper f] {L : X.Modules} (hL : IsInvertible L)
    {N : ℕ} (P : L.ProjPresentation f N) [IsFinite P.toProj] (K : X.OrderedAffineCover) :
    ∀ᶠ n : ℕ in atTop, (toOModulePresheaf f (L.tensorPow n)).eulerChar K =
      ((toOModulePresheaf f (L.tensorPow n)).cechFinrank K 0 : ℤ) := by
  obtain ⟨m, vanishing⟩ := ProjSpace.exists_forall_subsingleton_HSucc_twist P.toProj f P.toProj_π
  refine (eventually_ge_atTop m).mono fun n hn => eulerNumber_of_vanishing _ _ fun i => ?_
  have eqs := nonempty_cechEquiv_ofModules_of_isQuasicoherent_of_isSeparated f (L.tensorPow n)
    (isQuasicoherent_ofModules_of_locallyTrivial f _ (hL.tensorPow n).exists_trivialization)
    K (ProjSpace.stdCoverPullback P.toProj)
  have cmp := P.twistCechEquiv P.toProj rfl n
  have := vanishing n hn i
  exact ((eqs.2 i).some.trans (cmp.2 i).some).toEquiv.subsingleton

theorem exists_polynomial_coeff_pos_forall_eulerChar_tensorPow_eq
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsIntegral X]
    (d : ℕ) (hd : topologicalKrullDim X = d)
    (𝓛 : X.Modules) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (hfs : 𝓛.FiniteBySections f)
    (𝒦 : X.OrderedAffineCover) :
    ∃ q : Polynomial ℚ, 0 < q.coeff d ∧
      ∀ m : ℕ, ((toOModulePresheaf f (𝓛.tensorPow m)).eulerChar 𝒦 : ℚ) = q.eval (m : ℚ) := by
  obtain ⟨N, P, fin⟩ := hfs
  have : IsProper f := by rw [← P.toProj_π]; infer_instance
  obtain ⟨p, bound, eval⟩ := tensorPowerPolynomial f 𝓛 h𝓛 𝒦 hd.le
  obtain ⟨c, pos, lower⟩ :=
    ProjPresentation.exists_forall_mul_pow_le_cechFinrank_zero_tensorPow d hd.ge h𝓛 P fin
  refine ⟨p, pos.trans_le (coeff_bound bound ?_), eval⟩
  refine (eventually_rank h𝓛 P 𝒦).mono fun m hm => ?_
  rw [← eval m, hm, Int.cast_natCast]
  exact lower m 𝒦

end Scheme.Modules.FiniteBySections

end AlgebraicGeometry
