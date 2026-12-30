/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Data.Sym.Card
public import Nyll.AlgebraicCurves.Foundations.Polynomial.MacaulayMonomials
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Tactic.Choose
public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.ProjectiveSpace.Cover
public import Nyll.AlgebraicCurves.Geometry.Projective.ProjTwistDatum
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic

/-! # Graded presentations from compatible quotient maps

Project the generating ideal onto each homogeneous submodule. Its degree-d
relations are the prescribed kernel above the cutoff, and zero below it.
-/

public section

open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicCurves.Hilbert.Proofs.HilbertFunctionPoint.P2mWs30PointPackaging

theorem finrank_homogeneousSubmodule {n : ℕ} (A : Type*) [CommRing A] [Nontrivial A] (d : ℕ) :
    Module.finrank A ↥(homogeneousSubmodule (Fin (n + 1)) A d) = (n + d).choose n := by
  erw [homogeneousSubmodule_eq_finsupp_supported, Module.finrank_eq_nat_card_basis
    (basisRestrictSupport A {s : Fin (n + 1) →₀ ℕ | s.degree = d}), Nat.card_coe_set_eq,
    Set.ncard_eq_toFinset_card _ (Finsupp.finite_of_degree_eq d)]
  exact Macaulay.card_Mon n d

end AlgebraicCurves.Hilbert.Proofs.HilbertFunctionPoint.P2mWs30PointPackaging

namespace AlgebraicGeometry.HilbertFunctor

open AlgebraicCurves.Hilbert.Proofs.HilbertFunctionPoint.P2mWs30PointPackaging

universe u

theorem ambientProfile (n d : ℕ) (A : Type*) [CommRing A] :
    HasRank A ↥(homogeneousSubmodule (Fin (n + 1)) A d) ((n + d).choose n) := by
  have : Module.Free A ↥(homogeneousSubmodule (Fin (n + 1)) A d) := by
    rw [homogeneousSubmodule_eq_finsupp_supported]
    exact Module.Free.of_basis (basisRestrictSupport A {s : Fin (n + 1) →₀ ℕ | s.degree = d})
  refine ⟨inferInstance, fun p => ?_⟩
  have : Nontrivial A := ⟨⟨1, 0, fun e =>
    p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr (e.symm ▸ p.asIdeal.zero_mem))⟩⟩
  rw [Module.rankAtStalk_eq_finrank_of_free]
  exact finrank_homogeneousSubmodule A d

theorem exists_point_I_eq_span_of_forall_surjective_of_forall_projective
    (n m : ℕ) (A : Type u) [CommRing A] (h : ℕ → ℕ)
    (hlow : ∀ d : ℕ, d < m → h d = Nat.choose (n + d) n)
    (N : ℕ → Type u) [∀ d, AddCommGroup (N d)] [∀ d, Module A (N d)]
    (Θ : ∀ d : ℕ, ↥(MvPolynomial.homogeneousSubmodule (Fin (n + 1)) A d) →ₗ[A] N d)
    (_hfin : ∀ d : ℕ, m ≤ d → Module.Finite A (N d))
    (hproj : ∀ d : ℕ, m ≤ d → Module.Projective A (N d))
    (hrank : ∀ d : ℕ, m ≤ d → ∀ 𝔮 : PrimeSpectrum A, Module.rankAtStalk (N d) 𝔮 = h d)
    (hsurj : ∀ d : ℕ, m ≤ d → Function.Surjective (Θ d))
    (hmul : ∀ d : ℕ, m ≤ d → ∀ (F : MvPolynomial (Fin (n + 1)) A) (hF : F.IsHomogeneous d)
      (e : ℕ) (G : MvPolynomial (Fin (n + 1)) A) (hG : G.IsHomogeneous e),
      Θ d ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ = 0 →
        Θ (e + d) ⟨G * F, (MvPolynomial.mem_homogeneousSubmodule (e + d) (G * F)).mpr (hG.mul hF)⟩
          = 0) :
    ∃ p : Point A n h,
      p.I = Ideal.span {F : MvPolynomial (Fin (n + 1)) A | ∃ (d : ℕ) (hF : F.IsHomogeneous d), m ≤
        d ∧
        Θ d ⟨F, (MvPolynomial.mem_homogeneousSubmodule d F).mpr hF⟩ = 0} := by
  classical
  let H := homogeneousSubmodule (Fin (n + 1)) A
  let S := {f : MvPolynomial (Fin (n + 1)) A | ∃ (d : ℕ) (hf : f.IsHomogeneous d),
    m ≤ d ∧ Θ d ⟨f, hf⟩ = 0}
  let R (d : ℕ) : Submodule A (H d) := if m ≤ d then LinearMap.ker (Θ d) else ⊥
  let T (d : ℕ) := (R d).map (H d).subtype
  have product (g) (hg : g ∈ S) (a : MvPolynomial (Fin (n + 1)) A) (d : ℕ) :
      homogeneousComponent d (a * g) ∈ T d := by
    obtain ⟨j, hj, bound, zero⟩ := hg
    by_cases le : j ≤ d
    · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le le
      rw [homogeneousComponent_mul_of_isHomogeneous_right hj, add_comm j e]
      have hom := homogeneousComponent_isHomogeneous e a
      refine ⟨⟨_, hom.mul hj⟩, ?_, rfl⟩
      unfold R
      rw [ite_eq_left (bound.trans (Nat.le_add_left j e))]
      exact hmul j bound g hj e _ hom zero
    erw [← MvPolynomial.decomposition.decompose'_apply,
      DirectSum.coe_decompose_mul_of_right_mem_of_not_le (𝒜 := H) (a := a)
        (show g ∈ H j from hj) le]
    exact zero_mem _
  have rel (d : ℕ) : relations (Ideal.span S) d = R d := by
    apply le_antisymm
    · intro p hp
      have back : homogeneousComponent d p.val ∈ T d := by
        obtain ⟨r, a, g, eq⟩ := Submodule.mem_span_set'.mp
          (show p.val ∈ Ideal.span S from hp)
        rw [← eq, map_sum]
        exact Submodule.sum_mem _ fun i _ => product _ (g i).property (a i) d
      rw [homogeneousComponent_of_mem p.property, ite_eq_left rfl] at back
      obtain ⟨q, hq, eq⟩ := back
      exact (show q = p from Subtype.ext eq) ▸ hq
    · intro p hp
      by_cases high : m ≤ d
      · unfold R at hp
        rw [ite_eq_left high, LinearMap.mem_ker] at hp
        change p.val ∈ Ideal.span S
        exact Ideal.subset_span ⟨d, p.property, high, hp⟩
      unfold R at hp
      rw [ite_eq_right high, Submodule.mem_bot] at hp
      rw [hp]
      exact zero_mem _
  have graded := homogeneousComponent_mem_span S (fun f ⟨j, hj, _, _⟩ => ⟨j, hj⟩)
  refine ⟨⟨Ideal.span S, graded, fun d => ?_⟩, rfl⟩
  by_cases high : m ≤ d
  · have eq : relations (Ideal.span S) d = LinearMap.ker (Θ d) :=
      (rel d).trans (ite_eq_left high)
    let e := (Submodule.quotEquivOfEq _ _ eq).trans ((Θ d).quotKerEquivOfSurjective (hsurj d high))
    exact (show HasRank A (N d) (h d) from ⟨hproj d high, hrank d high⟩).transport e.symm
  have eq : relations (Ideal.span S) d = ⊥ := (rel d).trans (ite_eq_right high)
  rw [hlow d (not_le.mp high)]
  exact (ambientProfile n d A).transport (Submodule.quotEquivOfEqBot _ eq).symm

end AlgebraicGeometry.HilbertFunctor
