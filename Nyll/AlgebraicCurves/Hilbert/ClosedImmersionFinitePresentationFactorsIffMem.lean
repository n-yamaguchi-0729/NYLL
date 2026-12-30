/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.ProjectiveSpace.Basic
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Hilbert.Functor.Basic
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.ClosedImmersionFinitePresentationFactorsIff
public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.ModuleProjectiveIdealFgTmulEqZeroIffMapEqBot
public import Nyll.AlgebraicCurves.Hilbert.MapMemIffTmulMkQPieceEqZero
public import Nyll.SchemeTheory.RingTheory.Localization.IdealIffMapEqBotAway
public import Mathlib.Tactic.Ring.RingNF

/-! # The closed locus of a system of homogeneous equations

Raise the truncation degree one step at a time. At each step retain the
higher equations and adjoin the coordinate multiples. This gives a finite
system valid after any coefficient change, without choosing monomial bases.
-/

public section

namespace AlgebraicGeometry.HilbertFunctor

open MvPolynomial CategoryTheory NeronModelInfra
open scoped TensorProduct

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R A : Type} [CommRing R] [CommRing A] {n : ℕ}

private theorem dropLowest {S T : Set (MvPolynomial (Fin (n + 1)) A)} (m : ℕ)
    (graded : ∀ t ∈ T, ∃ d, t.IsHomogeneous d)
    (keep : ∀ x ∈ S, x.IsHomogeneous m ∨ x ∈ T)
    (bump : ∀ x ∈ S, ∀ i, X i * x ∈ T) {d : ℕ} (hd : m < d)
    {F : MvPolynomial (Fin (n + 1)) A} (mem : F ∈ Ideal.span S) (deg : F.IsHomogeneous d) :
    F ∈ Ideal.span T := by
  have stable (x) (hx : x ∈ Ideal.span T) : homogeneousComponent d x ∈ Ideal.span T := by
    rw [← decomposition.decompose'_apply x d]
    exact Ideal.homogeneous_span (homogeneousSubmodule (Fin (n + 1)) A) T graded d hx
  have product (x) (hx : x ∈ S) (a : MvPolynomial (Fin (n + 1)) A) :
      homogeneousComponent d (a * x) ∈ Ideal.span T := by
    rcases keep x hx with low | high
    · induction a using MvPolynomial.induction_on with
      | C r =>
        have hc : (C r * x).IsHomogeneous m := by
          simpa only [zero_add] using (isHomogeneous_C (Fin (n + 1)) r).mul low
        rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule m _).mpr hc),
          ite_eq_right hd.ne']
        exact Ideal.zero_mem _
      | add a b ha hb => rw [add_mul, map_add]; exact Ideal.add_mem _ ha hb
      | mul_X a i _ =>
        rw [mul_assoc]
        exact stable _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (bump x hx i)))
    · exact stable _ (Ideal.mul_mem_left _ _ (Ideal.subset_span high))
  have eq : homogeneousComponent d F = F := by
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule d _).mpr deg), ite_eq_left rfl]
  obtain ⟨r, a, g, rep⟩ := Submodule.mem_span_set'.mp mem
  rw [← eq, ← rep, map_sum]
  exact Ideal.sum_mem _ fun i _ => product _ (g i).property (a i)

private theorem finiteTests (I : Ideal (MvPolynomial (Fin (n + 1)) R))
    (graded : ∀ p ∈ I, ∀ d, homogeneousComponent d p ∈ I) (fg : I.FG) (m : ℕ) :
    ∃ S : Set (MvPolynomial (Fin (n + 1)) R), S.Finite ∧
      (∀ p ∈ S, p ∈ I ∧ ∃ d ≥ m, p.IsHomogeneous d) ∧
      ∀ (A : Type) [CommRing A] (ψ : R →+* A) (d : ℕ), m ≤ d →
        ∀ F ∈ I.map (MvPolynomial.map ψ), F.IsHomogeneous d →
          F ∈ Ideal.span (MvPolynomial.map ψ '' S) := by
  classical
  induction m with
  | zero =>
    obtain ⟨s, eq⟩ := fg
    let T := ⋃ p : ↥s,
      (fun d => homogeneousComponent d p.val) '' (Finset.range (p.val.totalDegree + 1) : Set ℕ)
    refine ⟨T, Set.finite_iUnion (fun p => Set.Finite.image _ (Finset.finite_toSet _)), ?_, ?_⟩
    · intro p hp
      obtain ⟨x, i, _, rfl⟩ := Set.mem_iUnion.mp hp
      exact ⟨graded _ (eq ▸ Ideal.subset_span x.property) _,
        i, Nat.zero_le _, homogeneousComponent_isHomogeneous _ _⟩
    · have sub : I ≤ Ideal.span T := by
        rw [← eq, Ideal.span_le]
        intro p hp
        rw [← sum_homogeneousComponent p]
        exact Ideal.sum_mem _ fun i hi => Ideal.subset_span
          (Set.mem_iUnion.mpr ⟨⟨p, hp⟩, i, hi, rfl⟩)
      intro A _ ψ d _ F mem _
      rw [← Ideal.map_span]
      exact Ideal.map_mono sub mem
  | succ m ih =>
    obtain ⟨S, finite, forms, test⟩ := ih
    let high := {p ∈ S | ∃ d ≥ m + 1, p.IsHomogeneous d}
    let T := high ∪ ⋃ i : Fin (n + 1), (fun p => X i * p) '' S
    have forms' : ∀ p ∈ T, p ∈ I ∧ ∃ d ≥ m + 1, p.IsHomogeneous d := by
      rintro p (hp | hp)
      · exact ⟨(forms p hp.1).1, hp.2⟩
      obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.mp hp
      obtain ⟨mem, d, hd, deg⟩ := forms x hx
      exact ⟨I.mul_mem_left _ mem, 1 + d, by omega, (isHomogeneous_X R i).mul deg⟩
    refine ⟨T, (finite.subset (show high ⊆ S from fun _ h => h.1)).union
      (Set.finite_iUnion fun i => finite.image _), forms', ?_⟩
    intro A _ ψ d hd F mem deg
    refine dropLowest m ?_ ?_ ?_ hd (test A ψ d (Nat.le_of_succ_le hd) F mem deg) deg
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨e, _, h⟩ := (forms' p hp).2
      exact ⟨e, h.map ψ⟩
    · rintro _ ⟨p, hp, rfl⟩
      obtain ⟨e, he, h⟩ := (forms p hp).2
      rcases he.eq_or_lt with rfl | lt
      · exact Or.inl (h.map ψ)
      · exact Or.inr ⟨p, Or.inl ⟨hp, e, lt, h⟩, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩ i
      exact ⟨X i * p, Or.inr (Set.mem_iUnion.mpr ⟨i, p, hp, rfl⟩), by rw [map_mul, map_X]⟩

private theorem sectionIdeal {h : ℕ → ℕ} (P : Point A n h) (d : ℕ)
    (F : MvPolynomial (Fin (n + 1)) A) (deg : F.IsHomogeneous d) :
    ∃ J : Ideal A, J.FG ∧ ∀ (B : Type) [CommRing B] (φ : A →+* B) (Q : Point B n h),
      Q.I = P.I.map (MvPolynomial.map φ) → (MvPolynomial.map φ F ∈ Q.I ↔ J.map φ = ⊥) := by
  have := P.projective_piece d
  obtain ⟨J, fg, eq⟩ := Module.Projective.exists_ideal_fg_forall_tmul_eq_zero_iff_map_eq_bot
    A (piece P.I d) (Submodule.Quotient.mk ⟨F, deg⟩)
  exact ⟨J, fg, fun B _ φ Q hQ =>
    (map_mem_iff_tmul_mkQ_piece_eq_zero n h A B φ P Q hQ d F deg).trans (eq B φ)⟩

theorem exists_closedImmersion_factors_iff_mem_of_homogeneous_fg
    (R : Type) [CommRing R] (n : ℕ) (h : ℕ → ℕ)
    (hbc : ∀ (A B : Type) [CommRing A] [CommRing B] (φ : A →+* B) (P : Point A n h),
        ∃ Q : Point B n h, Q.I = Ideal.map (MvPolynomial.map φ) P.I)
    (Hilb : Scheme.{0}) (πH : Hilb ⟶ Spec (CommRingCat.of R))
    (pt : ∀ (A : Type) [CommRing A] (ψ : R →+* A),
      Point A n h ≃ SchemeHomOver (Spec.map (CommRingCat.ofHom ψ)) πH)
    (hnat : ∀ (A B : Type) [CommRing A] [CommRing B] (ψ : R →+* A) (φ : A →+* B) (P : Point A n h)
      (Q : Point B n h),
        Q.I = Ideal.map (MvPolynomial.map φ) P.I →
        (pt B (φ.comp ψ) Q).val = Spec.map (CommRingCat.ofHom φ) ≫ (pt A ψ P).val)
    (I₀ : Ideal (MvPolynomial (Fin (n + 1)) R)) (hI₀ : ∀ p ∈ I₀, ∀ d : ℕ, homogeneousComponent d p
      ∈ I₀)
    (hfg : I₀.FG) (m : ℕ) :
    ∃ (C : Scheme.{0}) (ι : C ⟶ Hilb), IsClosedImmersion ι ∧ LocallyOfFinitePresentation ι ∧
      ∀ (A : Type) [CommRing A] (ψ : R →+* A) (P : Point A n h),
        (∃ c : Spec (CommRingCat.of A) ⟶ C, c ≫ ι = (pt A ψ P).val) ↔
          ∀ (d : ℕ), m ≤ d → ∀ F : MvPolynomial (Fin (n + 1)) A,
            F ∈ Ideal.map (MvPolynomial.map ψ) I₀ → F.IsHomogeneous d → F ∈ P.I := by
  classical
  obtain ⟨S, finite, forms, test⟩ := finiteTests I₀ hI₀ hfg m
  have : Finite S := finite.to_subtype
  let vanishes (A : Type) [CommRing A] (ψ : R →+* A) (P : Point A n h) :=
    ∀ s : S, MvPolynomial.map ψ s.val ∈ P.I
  let locus (A : Type) [CommRing A] (u : Spec (.of A) ⟶ Hilb) :=
    ∃ (ψ : R →+* A) (P : Point A n h), (pt A ψ P).val = u ∧ vanishes A ψ P
  have present (A : Type) [CommRing A] (u : Spec (.of A) ⟶ Hilb) :
      ∃ (ψ : R →+* A) (P : Point A n h), (pt A ψ P).val = u := by
    let ψ := (Spec.preimage (u ≫ πH)).hom
    have over : u ≫ πH = Spec.map (CommRingCat.ofHom ψ) := by
      unfold ψ
      rw [CommRingCat.ofHom_hom, Spec.map_preimage]
    exact ⟨ψ, (pt A ψ).symm ⟨u, over⟩, congrArg Subtype.val ((pt A ψ).apply_symm_apply ⟨u, over⟩)⟩
  have evaluate (A : Type) [CommRing A] (ψ : R →+* A) (P : Point A n h) :
      locus A (pt A ψ P).val ↔ vanishes A ψ P := by
    refine ⟨?_, fun ok => ⟨ψ, P, rfl, ok⟩⟩
    rintro ⟨χ, X, eq, ok⟩
    have same := (pt A χ X).property.symm.trans
      ((congrArg (· ≫ πH) eq).trans (pt A ψ P).property)
    have : χ = ψ := congrArg CommRingCat.Hom.hom (Spec.map_inj.mp same)
    subst χ
    exact (show X = P from (pt A ψ).injective (Subtype.ext eq)) ▸ ok
  have changeRing (A B : Type) [CommRing A] [CommRing B] (ψ : R →+* A) (φ : A →+* B)
      (P : Point A n h) :
      locus B (Spec.map (CommRingCat.ofHom φ) ≫ (pt A ψ P).val) ↔
        ∀ s : S, MvPolynomial.map φ (MvPolynomial.map ψ s.val) ∈ P.I.map (MvPolynomial.map φ) := by
    obtain ⟨Y, eq⟩ := hbc A B φ P
    rw [← hnat A B ψ φ P Y eq, evaluate]
    exact forall_congr' fun s => by rw [MvPolynomial.map_map, ← eq]
  obtain ⟨C, i, closed, fp, universal⟩ :=
    exists_isClosedImmersion_locallyOfFinitePresentation_forall_factors_iff_of_fg_idealCut
      Hilb locus (by
        rintro A B _ _ φ u ⟨ψ, P, rfl, ok⟩
        exact (changeRing A B ψ φ P).mpr fun s => Ideal.mem_map_of_mem _ (ok s)) (by
        intro A _ u J r span localTest
        obtain ⟨ψ, P, rfl⟩ := present A u
        refine (evaluate A ψ P).mpr fun s => ?_
        exact (mem_ideal_iff_forall_map_mem_map_localizationAway A r span P.I _).mpr
          fun j => (changeRing A _ ψ (algebraMap A (Localization.Away (r j))) P).mp
            (localTest j) s) (by
        intro U _ B _ e
        obtain ⟨ψ, P, he⟩ := present B (e.hom ≫ U.ι)
        have tests (s : S) := sectionIdeal P _ _
          ((forms s.val s.property).2.choose_spec.2.map ψ)
        choose J info using tests
        refine ⟨⨆ s, J s, Submodule.fg_iSup _ fun s => (info s).1, ?_⟩
        intro A _ φ
        obtain ⟨Y, eq⟩ := hbc B A φ P
        rw [← he, changeRing, Ideal.map_iSup, iSup_eq_bot, ← eq]
        exact forall_congr' fun s => (info s).2 A φ Y eq)
  refine ⟨C, i, closed, fp, fun A _ ψ P =>
    (universal A _).trans ((evaluate A ψ P).trans ?_)⟩
  constructor
  · intro ok d hd F mem deg
    refine (Ideal.span_le.mpr ?_ : Ideal.span (MvPolynomial.map ψ '' S) ≤ P.I)
      (test A ψ d hd F mem deg)
    rintro _ ⟨x, hx, rfl⟩
    exact ok ⟨x, hx⟩
  · intro all s
    obtain ⟨mem, d, hd, deg⟩ := forms s.val s.property
    exact all d hd _ (Ideal.mem_map_of_mem _ mem) (deg.map ψ)

end AlgebraicGeometry.HilbertFunctor
