/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Tactic.NormNum
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.OModulePresheafEulerChar
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.EulerCharacteristic.ProjSpacePolynomialNatDegreeLeEulerCharTwistStdCoverPullbackEq

/-! # The dimension polynomial on an acyclic tail of twists -/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

theorem OModulePresheaf.euler_of_acyclic {R : Type u} [CommRing R] [Nontrivial R]
    {V : Scheme.{u}} {π : V ⟶ Spec (.of R)} (M : OModulePresheaf π)
    (K : V.OrderedAffineCover) [Nonempty K.ι] (vanish : ∀ q, Subsingleton (M.HSucc K q)) :
    (M.eulerChar K : ℚ) = (Module.finrank R (M.H0 K) : ℚ) := by
  have tail (q : ℕ) : M.cechFinrank K (q + 1) = 0 := by
    have := vanish q
    change Module.finrank R (M.HSucc K q) = 0
    exact Module.finrank_zero_of_subsingleton
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt
    (Fintype.card_pos : 0 < Fintype.card K.ι))
  rw [OModulePresheaf.eulerChar_def, hn, Finset.sum_range_succ']
  simp only [tail, Nat.cast_zero, mul_zero, Finset.sum_const_zero, pow_zero, one_mul,
    zero_add, OModulePresheaf.cechFinrank_zero, Int.cast_natCast]

namespace ProjSpace

attribute [local instance] MvPolynomial.gradedAlgebra

theorem exists_polynomial_natDegree_le_forall_finrank_H0_twist_eq_of_forall_subsingleton_HSucc
    {k : Type u} [Field k] {n : ℕ} {Z : Scheme.{u}}
    (ι : Z ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)) [IsClosedImmersion ι] (D : ℕ)
    (hvan : ∀ d : ℕ, D ≤ d → ∀ i : ℕ,
      Subsingleton ((ProjSpace.twist (ι ≫ ProjSpace.π k n) ι d).HSucc (ProjSpace.stdCoverPullback
        ι) i)) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ n ∧
      ∀ d : ℕ, D ≤ d →
        (Module.finrank k ↥((ProjSpace.twist (ι ≫ ProjSpace.π k n) ι d).H0
          (ProjSpace.stdCoverPullback ι)) : ℚ) = P.eval (d : ℚ) := by
  have : Nonempty (stdCoverPullback ι).ι := ⟨ULift.up 0⟩
  exact (exists_polynomial_natDegree_le_forall_eulerChar_twist_stdCoverPullback_eq ι).imp
    fun _ hp => ⟨hp.1, fun d hd =>
      ((twist (ι ≫ π k n) ι d).euler_of_acyclic (stdCoverPullback ι) (hvan d hd)).symm.trans
        (hp.2 d)⟩

end ProjSpace
end AlgebraicGeometry
