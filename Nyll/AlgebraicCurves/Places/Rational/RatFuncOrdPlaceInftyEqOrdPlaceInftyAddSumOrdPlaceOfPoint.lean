/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Places.Rational.Basic
public import Nyll.AlgebraicCurves.Places.Rational.Infinity
public import Nyll.AlgebraicCurves.Places.Rational.InfinityArithmetic
public import Nyll.AlgebraicCurves.Places.Rational.FiniteOrder
public import Nyll.ValuedFieldTheory.Valuation.Subring.Integral.NatDegreeMapEqCardRoots
public import Nyll.ValuedFieldTheory.Valuation.Subring.Residue.ConstantRetraction
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Ideal.Nonunits
import Nyll.ValuedFieldTheory.Valuation.Subring.Integral.PrimitiveNormalization
import Nyll.AlgebraicCurves.Places.Rational.ResidueEvaluation
import Nyll.AlgebraicCurves.Places.Rational.RatFuncMapDomainEqOrdDivMap

/-!
# Specialization at infinity

An integral rational function with nonzero reduction admits a presentation
as a quotient of primitive polynomials. The order at infinity of its image
is the coefficient at infinity in the pushforward of the divisor.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Rational.Proofs.RationalInfinityReduction
open AlgebraicCurve AlgebraicCurve.RationalFunctionField
open scoped Polynomial

namespace DeuringRatFuncReduction

theorem map_eq_zero_of_not_isUnit {L R : Type*} [Field L] [Semiring R] (O : ValuationSubring L)
    (ρ : O →+* R) (hker : RingHom.ker ρ = IsLocalRing.maximalIdeal O) {z : O} (hz : ¬ IsUnit z) :
    ρ z = 0 := by
  exact RingHom.mem_ker.mp (show z ∈ RingHom.ker ρ from
    hker.symm ▸ (IsLocalRing.mem_maximalIdeal z).mpr hz)

theorem isUnit_of_map_ne_zero {L R : Type*} [Field L] [Semiring R] (O : ValuationSubring L)
    (ρ : O →+* R) (hker : RingHom.ker ρ = IsLocalRing.maximalIdeal O) {z : O} (hz : ρ z ≠ 0) :
    IsUnit z := by
  exact not_not.mp (mt (map_eq_zero_of_not_isUnit O ρ hker) hz)

section OrdLemmas

variable (k : Type*) [Field k]

open AlgebraicCurves.Places.Rational.Proofs
open RationalFunctionField_mapDomain_eq_ord_div_map_of_primitive.Ws14Port in
theorem ord_placeOfPoint_div (β : k) {p q : k[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    (placeOfPoint k β).ord (algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q) =
      (p.rootMultiplicity β : ℤ) - q.rootMultiplicity β := by
  rw [ord_div_eq _ (RatFunc.algebraMap_ne_zero hp) (RatFunc.algebraMap_ne_zero hq),
    ord_placeOfPoint_algebraMap β hp, ord_placeOfPoint_algebraMap β hq]

end OrdLemmas

section Counting

variable {E : Type*} [Field E] (A : ValuationSubring E)

open Classical in
theorem card_roots_map_eq (f : A[X]) :
    Multiset.card (f.map (algebraMap A E)).roots =
      Multiset.card f.roots +
        Multiset.card ((f.map (algebraMap A E)).roots.filter (fun β => β ∉ A)) := by
  let i := algebraMap A E
  let r := (f.map i).roots
  have split := congrArg Multiset.card (Multiset.filter_add_not (fun x => x ∈ A) r)
  have inside : r.filter (fun x => x ∈ A) = f.roots.map i := by
    have range : i.range = A.toSubring := Subring.range_subtype A.toSubring
    simpa only [range] using! Polynomial.filter_roots_map_range_eq_map_roots
      (f := i) A.subtype_injective f
  rw [Multiset.card_add, inside, Multiset.card_map] at split
  exact split.symm

open Classical in
theorem sum_count_eq_card_filter (R : Multiset E) (T : Finset E)
    (hT : ∀ β ∈ R, β ∉ A → β ∈ T) (hTA : ∀ β ∈ T, β ∉ A) :
    ∑ β ∈ T, R.count β = Multiset.card (R.filter (fun β => β ∉ A)) := by
  induction R using Multiset.induction_on with
  | empty => simp only [Multiset.count_zero, Finset.sum_const_zero, Multiset.filter_zero,
      Multiset.card_zero]
  | cons a R ih =>
    have tail := ih fun b hb => hT b (Multiset.mem_cons_of_mem hb)
    by_cases h : a ∈ A
    · have miss : a ∉ T := fun ha => hTA a ha h
      rw [Multiset.filter_cons_of_neg (p := fun b => b ∉ A) R (not_not.mpr h), ← tail]
      apply Finset.sum_congr rfl
      intro b hb
      exact Multiset.count_cons_of_ne (show b ≠ a from fun e => miss (e ▸ hb)) R
    · have hit := hT a (Multiset.mem_cons_self a R) h
      rw [Multiset.filter_cons_of_pos (p := fun b => b ∉ A) R h, Multiset.card_cons, ← tail]
      simp only [Multiset.count_cons, Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq' T a (fun _ => (1 : ℕ)), ite_eq_left hit]

end Counting

section Reduction

variable {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K E] [Algebra (RatFunc K) L]
  (A : ValuationSubring E)
  (hKA : ∀ k : K, algebraMap K E k ∈ A)
  (hArat : ∀ a : E, a ∈ A → ∃ k : K, A.valuation (a - algebraMap K E k) < 1)
  (O : ValuationSubring (RatFunc E)) (ρ : O →+* L)
  (hO : ∀ c : E, algebraMap E (RatFunc E) c ∈ O ↔ c ∈ A)
  (hker : RingHom.ker ρ = IsLocalRing.maximalIdeal O)
  (hρ : ∀ p : K[X], ∃ h : algebraMap E[X] (RatFunc E) (p.map (algebraMap K E)) ∈ O,
    ρ ⟨_, h⟩ = algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) p))

include hρ in
theorem polyK_mem (p : K[X]) : algebraMap E[X] (RatFunc E) (p.map (algebraMap K E)) ∈ O := by
  exact (hρ p).choose

include hρ in
theorem rho_polyK (p : K[X]) (h : algebraMap E[X] (RatFunc E) (p.map (algebraMap K E)) ∈ O) :
    ρ ⟨_, h⟩ = algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) p) := by
  exact (hρ p).choose_spec

include hρ in
theorem X_mem : (RatFunc.X : RatFunc E) ∈ O := by
  simpa only [Polynomial.map_X, RatFunc.algebraMap_X] using polyK_mem O ρ hρ Polynomial.X

include hρ in
theorem rho_X (h : (RatFunc.X : RatFunc E) ∈ O) :
    ρ ⟨RatFunc.X, h⟩ = algebraMap (RatFunc K) L RatFunc.X := by
  obtain ⟨_, e⟩ := hρ Polynomial.X
  rw [RatFunc.algebraMap_X] at e
  refine (congrArg ρ (Subtype.ext ?_)).trans e
  change RatFunc.X = algebraMap E[X] (RatFunc E) ((Polynomial.X : K[X]).map (algebraMap K E))
  rw [Polynomial.map_X, RatFunc.algebraMap_X]

/-- Embedding of constants. -/
noncomputable def constEmb : A →+* O :=
  (algebraMap E (RatFunc E)).restrict A O fun a ha => (hO a).mpr ha

@[scoped simp] theorem coe_constEmb (a : A) :
    ((constEmb A O hO a : O) : RatFunc E) = algebraMap E (RatFunc E) a := rfl
include hKA hker hρ in
theorem rho_constEmb (a : A) :
    ρ (constEmb A O hO a) =
      algebraMap (RatFunc K) L
        (algebraMap K (RatFunc K) (A.constantResidueRetraction hKA hArat a)) := by
  let i := constEmb A O hO
  have localMap := ValuationSubring.isLocalHom_of_extension
    (algebraMap E (RatFunc E)) hO i fun _ => rfl
  refine A.residue_eq_constant hKA hArat i localMap ρ hker
    ((algebraMap (RatFunc K) L).comp (algebraMap K (RatFunc K))) ?_ a
  intro k
  obtain ⟨_, e⟩ := hρ (Polynomial.C k)
  rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C] at e
  refine (congrArg ρ (Subtype.ext ?_)).trans e
  change algebraMap E (RatFunc E) (algebraMap K E k) =
    algebraMap E[X] (RatFunc E) ((Polynomial.C k).map (algebraMap K E))
  rw [Polynomial.map_C, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

/-- Embedding of the polynomial ring. -/
noncomputable def polyEmb : A[X] →+* O :=
  Polynomial.eval₂RingHom (constEmb A O hO) ⟨_, X_mem O ρ hρ⟩

theorem coe_polyEmb (p₀ : A[X]) :
    ((polyEmb A O ρ hO hρ p₀ : O) : RatFunc E) =
      algebraMap E[X] (RatFunc E) (p₀.map (algebraMap A E)) := by
  exact ValuationSubring.eval₂_eq_ratFunc (constEmb A O hO) ⟨_, X_mem O ρ hρ⟩
    O.subtype (algebraMap A E) (RingHom.id (RatFunc E)) (fun _ => rfl) rfl p₀

include hKA hArat hker in
theorem rho_polyEmb (p₀ : A[X]) :
    ρ (polyEmb A O ρ hO hρ p₀) =
      algebraMap (RatFunc K) L
        (algebraMap K[X] (RatFunc K) (p₀.map (A.constantResidueRetraction hKA hArat))) := by
  exact ValuationSubring.eval₂_eq_ratFunc (constEmb A O hO) ⟨_, X_mem O ρ hρ⟩ ρ
    (A.constantResidueRetraction hKA hArat) (algebraMap (RatFunc K) L)
    (rho_constEmb A hKA hArat O ρ hO hker hρ) (rho_X O ρ hρ _) p₀

theorem map_sigma_ne_zero (f₁ : A[X]) (h1 : ∃ n, f₁.coeff n = 1) :
    f₁.map (A.constantResidueRetraction hKA hArat) ≠ 0 := by
  exact ValuationSubring.map_ne_zero_of_coeff_one _ h1

include hKA hArat hker in
theorem isUnit_polyEmb (f₁ : A[X]) (h1 : ∃ n, f₁.coeff n = 1) :
    IsUnit (polyEmb A O ρ hO hρ f₁) := by
  refine isUnit_of_map_ne_zero O ρ hker ?_
  rw [rho_polyEmb A hKA hArat O ρ hO hker hρ]
  exact (map_ne_zero _).mpr (RatFunc.algebraMap_ne_zero (map_sigma_ne_zero A hKA hArat _ h1))

omit [Algebra K E] in
private theorem primitive {σ : A →+* K} (ker : RingHom.ker σ = IsLocalRing.maximalIdeal A)
    {p : A[X]} (hp : p.map σ ≠ 0) : ∃ i, p.coeff i ∉ IsLocalRing.maximalIdeal A := by
  by_contra! h
  apply hp
  ext i
  rw [Polynomial.coeff_map, Polynomial.coeff_zero, ← RingHom.mem_ker, ker]
  exact h i

omit [Algebra K E] in
private theorem atInfinity [IsAlgClosed E] [DecidableEq (RatFunc K)] [DecidableEq (RatFunc E)]
    (σ : A →+* K) (ker : RingHom.ker σ = IsLocalRing.maximalIdeal A)
    (p q : A[X]) (hp : p.map σ ≠ 0) (hq : q.map σ ≠ 0)
    (D : Divisor E (RatFunc E))
    (hD : ∀ w, D w = w.ord (algebraMap E[X] (RatFunc E) (p.map (algebraMap A E)) /
      algebraMap E[X] (RatFunc E) (q.map (algebraMap A E))))
    (S : Finset E) (hSA : ∀ b ∈ S, b ∉ A)
    (hS : ∀ b : E, b ∉ A → D (placeOfPoint E b) ≠ 0 → b ∈ S) :
    (placeInfty K).ord (algebraMap K[X] (RatFunc K) (p.map σ) /
      algebraMap K[X] (RatFunc K) (q.map σ)) =
      D (placeInfty E) + ∑ b ∈ S, D (placeOfPoint E b) := by
  classical
  let sp (w : Place E (RatFunc E)) :=
    match placeEquivOption E w with
    | none => placeInfty K
    | some b => if h : b ∈ A then placeOfPoint K (σ ⟨b, h⟩) else placeInfty K
  have good (a : A) : sp (placeOfPoint E a) = placeOfPoint K (σ a) := by
    simp only [sp, placeEquivOption_placeOfPoint, dite_eq_left a.property]
  have bad (b : E) (hb : b ∉ A) : sp (placeOfPoint E b) = placeInfty K := by
    simp only [sp, placeEquivOption_placeOfPoint, dite_eq_right hb]
  have inf : sp (placeInfty E) = placeInfty K := by
    simp only [sp, placeEquivOption_placeInfty]
  have red (a : A) (ha : a ∈ IsLocalRing.maximalIdeal A) : σ a = 0 :=
    RingHom.mem_ker.mp (ker.symm ▸ ha)
  have spec := mapDomain_eq_ord_div_map_of_primitive σ red sp good bad inf p q
    (primitive A ker hp) (primitive A ker hq) D hD (placeInfty K)
  rw [← spec, ← inf, Finsupp.mapDomain_apply_eq_sum]
  have absent : placeInfty E ∉ S.image (placeOfPoint E) := by
    rintro h
    obtain ⟨b, _, eq⟩ := Finset.mem_image.mp h
    exact placeOfPoint_ne_placeInfty E b eq
  rw [← Finset.sum_image (placeOfPoint_injective E).injOn, ← Finset.sum_insert absent]
  apply Finset.sum_subset
  · intro w hw
    obtain ⟨mem, eq⟩ := Finset.mem_filter.mp hw
    rcases eq_placeOfPoint_or_eq_placeInfty E w with ⟨b, rfl⟩ | rfl
    · have out : b ∉ A := by
        intro hb
        apply placeOfPoint_ne_placeInfty K (σ ⟨b, hb⟩)
        rw [← good, ← inf]
        exact eq
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨b, hS b out (Finsupp.mem_support_iff.mp mem), rfl⟩)
    · exact Finset.mem_insert_self _ _
  · intro w hw miss
    have eq : sp w = sp (placeInfty E) := by
      rcases Finset.mem_insert.mp hw with rfl | h
      · rfl
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
      exact (bad b (hSA _ hb)).trans inf.symm
    exact not_not.mp fun nz => miss (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr nz, eq⟩)

include hKA hArat hO hker hρ in
theorem main [IsAlgClosed E] [DecidableEq (RatFunc K)] [DecidableEq (RatFunc E)]
    (G : O) (N : RatFunc K) (hN : N ≠ 0) (hGN : ρ G = algebraMap (RatFunc K) L N)
    (S : Finset E) (hSA : ∀ β ∈ S, β ∉ A)
    (hS : ∀ β : E, β ∉ A → (placeOfPoint E β).ord (G : RatFunc E) ≠ 0 → β ∈ S) :
    (placeInfty K).ord N =
      (placeInfty E).ord (G : RatFunc E) + ∑ β ∈ S, (placeOfPoint E β).ord (G : RatFunc E) := by
  classical
  let σ := A.constantResidueRetraction hKA hArat
  have hn : ρ G ≠ 0 := hGN.symm ▸ (map_ne_zero (algebraMap (RatFunc K) L)).mpr hN
  let ι := polyEmb A O ρ hO hρ
  obtain ⟨p, q, hp, hq, e⟩ := A.exists_primitive_fraction (RingHom.id (RatFunc E)) hO
    ι (coe_polyEmb A O ρ hO hρ) ρ hker σ (algebraMap (RatFunc K) L)
    (rho_polyEmb A hKA hArat O ρ hO hker hρ) G.val G rfl hn
  have small : N = algebraMap K[X] (RatFunc K) (p.map σ) /
      algebraMap K[X] (RatFunc K) (q.map σ) := by
    apply (eq_div_iff (RatFunc.algebraMap_ne_zero hq)).mpr
    apply (algebraMap (RatFunc K) L).injective
    have h := congrArg ρ e
    unfold ι at h
    rw [map_mul, hGN, rho_polyEmb A hKA hArat O ρ hO hker hρ,
      rho_polyEmb A hKA hArat O ρ hO hker hρ] at h
    rw [map_mul]
    exact h
  have large : (G : RatFunc E) = algebraMap E[X] (RatFunc E) (p.map (algebraMap A E)) /
      algebraMap E[X] (RatFunc E) (q.map (algebraMap A E)) := by
    have nq : q ≠ 0 := fun h => hq (by rw [h, Polynomial.map_zero])
    apply (eq_div_iff (RatFunc.algebraMap_ne_zero
      ((Polynomial.map_ne_zero_iff (IsFractionRing.injective A E)).mpr nq))).mpr
    rw [← coe_polyEmb A O ρ hO hρ, ← coe_polyEmb A O ρ hO hρ]
    exact congrArg Subtype.val e
  have nz : G.val ≠ 0 := fun h => hn ((congrArg ρ (show G = 0 from Subtype.ext h)).trans
    (map_zero ρ))
  let D : Divisor E (RatFunc E) := ⟨(finite_setOf_ord_ne_zero nz).toFinset,
    fun w => w.ord G.val, fun _ => (finite_setOf_ord_ne_zero nz).mem_toFinset⟩
  rw [small]
  exact atInfinity A σ (A.ker_constantResidueRetraction hKA hArat) p q hp hq D
    (fun w => congrArg w.ord large) S hSA hS

end Reduction

end DeuringRatFuncReduction
end AlgebraicCurves.Places.Rational.Proofs.RationalInfinityReduction

namespace AlgebraicCurve.RationalFunctionField

open _root_.AlgebraicCurves.Places.Rational.Proofs.RationalInfinityReduction
open _root_.AlgebraicCurve _root_.AlgebraicCurve.RationalFunctionField
open scoped _root_.Polynomial


open
  _root_.AlgebraicCurves.Places.Rational.Proofs.RationalInfinityReduction.DeuringRatFuncReduction in
theorem ord_placeInfty_eq_ord_placeInfty_add_sum_ord_placeOfPoint_of_reduction
    (K E L : Type*) [Field K] [Field E] [Field L] [Algebra K E] [IsAlgClosed E]
    [DecidableEq (RatFunc K)] [DecidableEq (RatFunc E)] [Algebra (RatFunc K) L]
    (A : ValuationSubring E)
    (hKA : ∀ k : K, algebraMap K E k ∈ A)
    (hArat : ∀ a : E, a ∈ A → ∃ k : K, A.valuation (a - algebraMap K E k) < 1)
    (O : ValuationSubring (RatFunc E)) (ρ : O →+* L)
    (hO : ∀ c : E, algebraMap E (RatFunc E) c ∈ O ↔ c ∈ A)
    (hker : RingHom.ker ρ = IsLocalRing.maximalIdeal O)
    (hρ : ∀ p : K[X],
      ∃ h : algebraMap E[X] (RatFunc E) (p.map (algebraMap K E)) ∈ O,
        ρ ⟨_, h⟩ = algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) p))
    (G : O) (N : RatFunc K) (hN : N ≠ 0) (hGN : ρ G = algebraMap (RatFunc K) L N)
    (S : Finset E) (hSA : ∀ β ∈ S, β ∉ A)
    (hS : ∀ β : E, β ∉ A → (placeOfPoint E β).ord (G : RatFunc E) ≠ 0 → β ∈ S) :
    (placeInfty K).ord N =
      (placeInfty E).ord (G : RatFunc E) + ∑ β ∈ S, (placeOfPoint E β).ord (G : RatFunc E) :=
  main A hKA hArat O ρ hO hker hρ G N hN hGN S hSA hS
end AlgebraicCurve.RationalFunctionField
end ProofImplementation
