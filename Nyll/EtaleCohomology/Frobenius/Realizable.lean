/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.WeilIICurveBound

/-!
# Realizability for the weight-zero systems in the splitting argument

The quotient of a pure system need not come with a choice of companions.
For the internal Hom between pure systems of equal weight, the local roots
have norm one. The contragredient provides the missing conjugate roots
at all closed points simultaneously.
-/

public section

universe u

open AlgebraicGeometry AlgebraicGeometry.SmallEtale Stacks.EtaleCohomology Polynomial Matrix

namespace EtaleCohomology

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} [ConnectedSpace X]
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] (x : GeometricPoint X)
    {K : Type*} [Field K] [TopologicalSpace K] {r : ℕ}
    (ι : K →+* ℂ) (ρ : EtaleFundamentalGroup X x →* GL (Fin r) K)

/-- Pointwise purity of weight zero supplies both inputs to the curve
weight bound for the chosen embedding alone. -/
theorem mixed_and_realizable_of_norm_eq_one (q : ℕ) (hρ : Continuous ρ)
    (h : ∀ (y : closedPoints X) (z : ℂ),
      (((ρ (geometricFrobeniusFamily f x y) : GL (Fin r) K) :
        Matrix (Fin r) (Fin r) K).charpoly.map ι).IsRoot z → ‖z‖ = 1) :
    IsPointwiseMixedOfWeightLE f x q ι 0 ρ ∧ IsIotaRealizable f x ι ρ := by
  refine ⟨fun y z hz => ⟨0, le_rfl, by
    rw [h y z hz, Int.cast_zero, mul_zero, zero_div, Real.rpow_zero]⟩, r,
    Stacks.EtaleCohomology.contragredient ρ, continuous_contragredient hρ, fun y n => ?_⟩
  let P := ((ρ (geometricFrobeniusFamily f x y) : GL (Fin r) K) :
    Matrix (Fin r) (Fin r) K).charpoly
  have hm : (P.map ι).Monic := (Matrix.charpoly_monic _).map ι
  have he := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm
    IsAlgClosed.card_roots_eq_natDegree
  have hc := map_conj_prod_mul_dualCharpoly (P.map ι).roots
    (fun z hz => h y z ((Polynomial.mem_roots hm.ne_zero).mp hz))
  rw [he] at hc
  have hn := congrArg (fun Q => Q.coeff n) hc
  simp only [Polynomial.coeff_map] at hn
  rw [charpoly_contragredient, ← Polynomial.coeff_map, Polynomial.map_mul, ← dualCharpoly_map]
  obtain ⟨c, hc'⟩ := Complex.conj_eq_iff_real.mp hn
  exact ⟨c, hc'.symm⟩

/-- A direct sum decomposition of local characteristic polynomials suffices
to exhibit a quotient as realizable, even if the original exact sequence
does not split as a representation. -/
theorem isIotaRealizable_of_charpoly_mul {s t : ℕ}
    (A : EtaleFundamentalGroup X x →* GL (Fin s) K) (hA : Continuous A)
    (V : EtaleFundamentalGroup X x →* GL (Fin t) K)
    (he : ∀ y : closedPoints X, let F := geometricFrobeniusFamily f x y
      ((ρ F : Matrix (Fin r) (Fin r) K).charpoly *
        (A F : Matrix (Fin s) (Fin s) K).charpoly) =
        (V F : Matrix (Fin t) (Fin t) K).charpoly)
    (hv : ∀ (y : closedPoints X) (n : ℕ),
      ι ((V (geometricFrobeniusFamily f x y) : Matrix (Fin t) (Fin t) K).charpoly.coeff n) ∈
        Set.range ((↑) : ℝ → ℂ)) :
    IsIotaRealizable f x ι ρ := by
  refine ⟨s, A, hA, fun y n => ?_⟩
  rw [he y]
  exact hv y n

end EtaleCohomology
