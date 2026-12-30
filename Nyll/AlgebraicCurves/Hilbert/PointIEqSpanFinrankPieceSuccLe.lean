/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.Projective
public import Nyll.AlgebraicCurves.Hilbert.PointHilbertFunctionOfMemIff
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.Tactic.Abel
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.AlgebraicCurves.Hilbert.LinearEquivBaseChangePieceMap
public import StacksFrontier.RingTheory.Module.SurjectivityLocusOpen

/-! # Generation in the truncation degree

A projective quotient has a section. Testing the section for surjectivity
on residue fields gives a common criterion for both the first relation
and the propagation of relations to the next degree.
-/

public section

namespace AlgebraicGeometry.HilbertFunctor

open MvPolynomial
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

variable {A M N : Type} [CommRing A]

private theorem HasRank.injective_of_bounds [AddCommGroup M] [Module A M] [Module.Finite A M]
    [AddCommGroup N] [Module A N] [Module.Finite A N] {r : ℕ}
    (rank : HasRank A N r) (q : M →ₗ[A] N) (onto : Function.Surjective q)
    (bound : ∀ p : PrimeSpectrum A,
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[A] M) ≤ r) :
    Function.Injective q := by
  have : Module.Projective A N := rank.1
  obtain ⟨s, inverse⟩ := Module.projective_lifting_property q LinearMap.id onto
  have full : Function.Surjective s := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.Quotient.subsingleton_iff.mp
    apply (Module.support_eq_empty_iff (R := A)).mp
    refine Set.eq_empty_iff_forall_notMem.mpr fun p => ?_
    change p ∈ (Module.support A (M ⧸ s.range))ᶜ
    rw [← s.setOf_localizedMap_atPrime_surjective_eq_compl_support,
      s.surjectivityLocus_eq_and_isOpen_and_surjective_away.1]
    let K := p.asIdeal.ResidueField
    have sectionK : (q.baseChange K).comp (s.baseChange K) = LinearMap.id := by
      rw [← LinearMap.baseChange_comp, inverse, LinearMap.baseChange_id]
    have inj : Function.Injective (s.baseChange K) :=
      Function.LeftInverse.injective (g := q.baseChange K) fun x => LinearMap.congr_fun sectionK x
    have dim : Module.finrank K (K ⊗[A] N) = r := by
      rw [← rank.2 p, Module.rankAtStalk_eq]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm ((s.baseChange K).finrank_le_finrank_of_injective inj)
        ((bound p).trans dim.ge))).mp inj
  have left : Function.LeftInverse s q := by
    intro x
    obtain ⟨y, rfl⟩ := full x
    exact congrArg s (LinearMap.congr_fun inverse y)
  exact left.injective

private theorem propagate {n : ℕ} {h : ℕ → ℕ} (P : Point A n h) (e : ℕ)
    (step : ∀ (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous e) ∧ J = Ideal.span s) →
      Module.finrank K (piece J e) = h e → Module.finrank K (piece J (e + 1)) ≤ h (e + 1)) :
    relations P.I (e + 1) ≤
      relations (Ideal.span {p | p ∈ P.I ∧ p.IsHomogeneous e}) (e + 1) := by
  let S := {p | p ∈ P.I ∧ p.IsHomogeneous e}
  let J := Ideal.span S
  have sub : J ≤ P.I := Ideal.span_le.mpr fun _ hp => hp.1
  have same : relations P.I e = relations J e :=
    le_antisymm (fun p hp => Ideal.subset_span (s := S) ⟨hp, p.property⟩) (fun _ hp => sub hp)
  have graded : ∀ p ∈ J, ∀ d, homogeneousComponent d p ∈ J := by
    intro p hp d
    rw [← MvPolynomial.decomposition.decompose'_apply p d]
    exact Ideal.homogeneous_span (homogeneousSubmodule (Fin (n + 1)) A) S
      (fun x hx => ⟨e, hx.2⟩) d hp
  have le : relations J (e + 1) ≤ relations P.I (e + 1) := fun _ hp => sub hp
  have inj : Function.Injective (Submodule.factor le) := by
    apply (P.pieces (e + 1)).injective_of_bounds _ (Submodule.factor_surjective le)
    intro p
    let K := p.asIdeal.ResidueField
    have changeRing := (exists_linearEquiv_baseChange_piece_map n A K J graded).2
    rw [(changeRing (e + 1)).choose.finrank_eq]
    refine step K _ ⟨MvPolynomial.map (algebraMap A K) '' S, ?_, Ideal.map_span _ _⟩ ?_
    · rintro _ ⟨u, hu, rfl⟩
      exact hu.2.map _
    · have rank := (P.pieces e).transport (Submodule.quotEquivOfEq _ _ same)
      have : Module.Projective A (piece J e) := rank.1
      rw [← (changeRing e).choose.finrank_eq, ← rank.2 p, Module.rankAtStalk_eq]
  intro x hx
  apply (Submodule.Quotient.mk_eq_zero (relations J (e + 1))).mp
  apply (map_eq_zero_iff _ inj).mp
  exact (Submodule.Quotient.mk_eq_zero (relations P.I (e + 1))).mpr hx

theorem Point.I_eq_span_of_forall_finrank_piece_succ_le
    (n m : ℕ) (h : ℕ → ℕ) (h₁ : ∀ d, d < m → h d = Nat.choose (n + d) n)
    (h₂ : ∀ e, m ≤ e → ∀ (K : Type) [Field K] (J : Ideal (MvPolynomial (Fin (n + 1)) K)),
      (∃ s : Set (MvPolynomial (Fin (n + 1)) K), (∀ p ∈ s, p.IsHomogeneous e) ∧ J = Ideal.span s) →
      Module.finrank K (piece J e) = h e → Module.finrank K (piece J (e + 1)) ≤ h (e + 1))
    (A : Type) [CommRing A] (P : Point A n h) :
    P.I = Ideal.span {p | p ∈ P.I ∧ p.IsHomogeneous m} := by
  let J := Ideal.span {p | p ∈ P.I ∧ p.IsHomogeneous m}
  have every (d : ℕ) : relations P.I d ≤ relations J d := by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      rcases lt_trichotomy d m with low | rfl | high
      · have ambient := ambientProfile n d A
        have := ambient.1
        have inj := (P.pieces d).injective_of_bounds (relations P.I d).mkQ
          (relations P.I d).mkQ_surjective (fun p => by
            rw [h₁ d low, ← ambient.2 p, Module.rankAtStalk_eq])
        rw [← Submodule.ker_mkQ (relations P.I d), LinearMap.ker_eq_bot.mpr inj]
        exact bot_le
      · exact fun p hp => Ideal.subset_span (s := {p | p ∈ P.I ∧ p.IsHomogeneous d})
          ⟨hp, p.property⟩
      · obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt high)
        have sub : Ideal.span {p | p ∈ P.I ∧ p.IsHomogeneous e} ≤ J :=
          Ideal.span_le.mpr fun x hx => ih e (Nat.lt_succ_self e) (show
            (⟨x, hx.2⟩ : ↥(homogeneousSubmodule (Fin (n + 1)) A e)) ∈ relations P.I e from hx.1)
        exact (propagate P e (h₂ e (Nat.le_of_lt_succ high))).trans (fun _ hp => sub hp)
  refine le_antisymm (fun x hx => ?_) (Ideal.span_le.mpr fun _ hp => hp.1)
  rw [← sum_homogeneousComponent x]
  exact Ideal.sum_mem J fun d _ => every d (show
    (⟨_, homogeneousComponent_mem d x⟩ : ↥(homogeneousSubmodule (Fin (n + 1)) A d)) ∈
      relations P.I d from P.homogeneous x hx d)

end AlgebraicGeometry.HilbertFunctor
