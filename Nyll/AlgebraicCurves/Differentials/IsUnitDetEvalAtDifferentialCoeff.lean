/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Nyll.AlgebraicCurves.Places.Evaluation.Evaluation
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.EssFiniteTypeTranscendental
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.FiniteFinrankRegularDifferentialsEqGenus

/-! # Independent evaluations of regular differentials

The evaluation functions of a basis are independent because a nonzero
form has only finitely many zeroes. The columns therefore span the
coordinate space. Choosing a basis among these columns gives the points,
and independence of the rows rules out a section of the complementary
canonical divisor.
-/

@[expose] public section

noncomputable section

open KaehlerDifferential

namespace AlgebraicCurve

namespace GeneralPositionProof

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- An effective divisor of dimension one has exactly the constant sections. -/
theorem lSpace_eq_constants {D : Divisor K F} (hD : 0 ≤ D) (hell : ell D = 1) :
    LSpace D = LinearMap.range (Algebra.linearMap K F) := by
  have : FiniteDimensional K (LSpace D) :=
    FiniteDimensional.of_finrank_pos (show 0 < ell D by rw [hell]; exact zero_lt_one)
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨c, rfl⟩
    exact lSpace_mono hD (algebraMap_mem_lSpace_zero c)
  · rw [LinearMap.finrank_range_of_inj (f := Algebra.linearMap K F)
      (algebraMap K F).injective, Module.finrank_self]
    exact hell.symm

theorem exists_eq_algebraMap_of_ell_eq_one {D : Divisor K F} (hD : 0 ≤ D) (hell : ell D = 1)
    {f : F} (hf : f ∈ LSpace D) : ∃ c : K, f = algebraMap K F c := by
  rw [lSpace_eq_constants hD hell] at hf
  obtain ⟨c, eq⟩ := hf
  exact ⟨c, eq.symm⟩

theorem exists_ord_neg_of_forall_ne (hell : ell (0 : Divisor K F) = 1) {f : F}
    (hf : ∀ c : K, f ≠ algebraMap K F c) : ∃ v : Place K F, v.ord f < 0 := by
  by_contra! nonnegative
  have h : f ∈ LSpace (0 : Divisor K F) := mem_lSpace_iff_ord.mpr
    (.inr fun v => by rw [FunLike.coe_zero, Pi.zero_apply, neg_zero]; exact nonnegative v)
  obtain ⟨c, eq⟩ := exists_eq_algebraMap_of_ell_eq_one le_rfl hell h
  exact hf c eq

theorem infinite_place [Infinite K] (hell : ell (0 : Divisor K F) =
  1) {x : F} (hx : Transcendental K x) :
    Infinite (Place K F) := by
  have attained (a : K) : ∃ v : Place K F, v.HasValue x a := by
    suffices pole : ∃ v : Place K F, v.ord (x - algebraMap K F a)⁻¹ < 0 by
      obtain ⟨v, neg⟩ := pole
      rw [v.ord_inv, neg_lt_zero] at neg
      exact ⟨v, (v.hasValue_iff_vanishesAt_sub x a).mpr (v.vanishesAt_iff.mpr (.inr neg))⟩
    apply exists_ord_neg_of_forall_ne hell
    intro c eq
    have e := congrArg Inv.inv eq
    rw [inv_inv, ← map_inv₀] at e
    apply hx
    rw [sub_eq_iff_eq_add.mp e, ← map_add]
    exact isAlgebraic_algebraMap _
  choose point value using attained
  refine Infinite.of_injective point fun a b eq => ?_
  have h : (point b).HasValue x a := eq ▸ value a
  exact h.unique (value b)

theorem differentialCoeff_mem [Nontrivial (Ω[F⁄K])] {η : Ω[F⁄K]}
    (hη : η ∈ regularDifferentials K F) (v : Place K F) [v.DCoordGenerates] :
    v.differentialCoeff η ∈ v.toValuationSubring :=
  v.integral_iff_order.mpr ((v.regularFormImage_iff_order η).mp
    ((v.mem_regularFormImage η).mpr (mem_regularDifferentials_iff.mp hη v)))

section Curve

variable [IsAlgClosed K] [IsCurveOver K F] [∀ v : Place K F, v.DCoordGenerates]

/-- Evaluate the coefficient of a regular differential in the local parameter at a place. -/
def evalFunctional (v : Place K F) : ↥(regularDifferentials K F) →ₗ[K] K := by
  let coeff := (v.parameterEquiv.symm.restrictScalars K).toLinearMap.comp
    (regularDifferentials K F).subtype
  have rational := v.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed v)
  have integral (η : regularDifferentials K F) : coeff η ∈ v.toValuationSubring :=
    differentialCoeff_mem η.property v
  exact
    { toFun := fun η => v.evalAt (coeff η)
      map_add' := fun x y => (congrArg v.evalAt (map_add coeff x y)).trans
        (v.evalAt_add_of_mem rational (integral x) (integral y))
      map_smul' := fun a x => (congrArg v.evalAt (map_smul coeff a x)).trans
        (v.evalAt_smul_of_mem rational a (integral x)) }

theorem eq_zero_of_forall_evalFunctional_eq_zero [HasCanonicalDivisor (K := K) (F := F)]
    [Infinite (Place K F)] (θ : ↥(regularDifferentials K F))
    (h : ∀ v : Place K F, evalFunctional v θ = 0) : θ = 0 := by
  by_contra nonzero
  have nz : (θ : Ω[F⁄K]) ≠ 0 := fun eq => nonzero (Subtype.ext eq)
  obtain ⟨v, outside⟩ := Infinite.exists_notMem_finset (canonicalDivisorOf nz).support
  have order := Finsupp.notMem_support_iff.mp outside
  have rational := v.isRational_iff_deg_eq_one.mpr (IsCurveOver.deg_eq_one_of_isAlgClosed v)
  exact v.evalAt_ne_zero rational (v.differentialCoeff_ne_zero nz) order (h v)

variable [HasCanonicalDivisor (K := K) (F := F)]

omit [IsAlgClosed K] in
theorem smul_mem_of_mem_lSpace {ω : Ω[F⁄K]} (hω : ω ≠ 0) {D : Divisor K F} (hD : ∀ v, 0 ≤ D v)
    {f : F} (hf : f ∈ LSpace (canonicalDivisorOf hω - D)) (hf0 : f ≠ 0) :
    f • ω ∈ regularDifferentials K F ∧
      ∀ v : Place K F, D v ≤ v.ord (v.differentialCoeff (f • ω)) := by
  refine ⟨(RegularDifferentialsFinrank.smul_mem_regularDifferentials_iff hω f).mpr
    (lSpace_mono (sub_le_self _ (show 0 ≤ D from hD)) hf), ?_⟩
  intro v
  have bound := (mem_lSpace_iff_ord.mp hf).resolve_left hf0 v
  rw [sub_apply, canonicalDivisorOf_apply] at bound
  change D v ≤ v.ordDifferential (f • ω)
  rw [v.ordDifferential_smul hf0 (v.differentialCoeff_ne_zero hω)]
  omega

omit [∀ v : Place K F, v.DCoordGenerates] [HasCanonicalDivisor (K := K) (F := F)] in
theorem degree_sum_single {n : ℕ} (v : Fin n → Place K F) :
    Divisor.degree (∑ j, Finsupp.single (v j) (1 : ℤ) : Divisor K F) = n := by
  simp only [map_sum, Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed,
    Nat.cast_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

theorem exists_isUnit_det [Infinite (Place K F)] {n : ℕ}
    (b : Module.Basis (Fin n) K ↥(regularDifferentials K F)) :
    ∃ v : Fin n → Place K F,
      IsUnit (Matrix.det (Matrix.of fun i j : Fin n => evalFunctional (v j) (b i))) := by
  classical
  let E := LinearMap.pi (evalFunctional (K := K) (F := F))
  have ker : LinearMap.ker E = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun θ eq => ?_
    exact eq_zero_of_forall_evalFunctional_eq_zero θ (congrFun eq)
  have span := span_flip_eq_top_iff_linearIndependent.mpr (b.linearIndependent.map' E ker)
  let B := Module.Basis.ofSpan span.ge
  let σ := B.indexEquiv (Pi.basisFun K (Fin n))
  have columns (j : Fin n) : B (σ.symm j) ∈ Set.range (flip (E ∘ b)) :=
    Module.Basis.ofSpan_subset span.ge ⟨σ.symm j, rfl⟩
  choose v col using columns
  refine ⟨v, ?_⟩
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_col_iff_isUnit]
  change LinearIndependent K (fun j => flip (E ∘ b) (v j))
  have eq : (fun j => flip (E ∘ b) (v j)) = B ∘ σ.symm := funext col
  rw [eq]
  exact B.linearIndependent.comp σ.symm σ.symm.injective

omit [HasCanonicalDivisor (K := K) (F := F)] in
theorem injective_of_isUnit_det {n : ℕ} (b : Module.Basis (Fin n) K ↥(regularDifferentials K F))
    {v : Fin n → Place K F}
    (h : IsUnit (Matrix.det (Matrix.of fun i j : Fin n => evalFunctional (v j) (b i)))) :
    Function.Injective v := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_col_iff_isUnit] at h
  exact fun i j eq => h.injective (funext fun k =>
    congrArg (fun w => evalFunctional w (b k)) eq)

theorem lSpace_eq_bot_of_isUnit_det {n : ℕ} (b : Module.Basis (Fin n) K ↥(regularDifferentials K F))
    {v : Fin n → Place K F}
    (h : IsUnit (Matrix.det (Matrix.of fun i j : Fin n => evalFunctional (v j) (b i))))
    {ω : Ω[F⁄K]} (hω : ω ≠ 0) :
    LSpace (canonicalDivisorOf hω - ∑ j, Finsupp.single (v j) (1 : ℤ)) = ⊥ := by
  let E := LinearMap.pi fun i => evalFunctional (v i)
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_row_iff_isUnit] at h
  have inj : Function.Injective E := LinearMap.injective_of_linearIndependent b.span_eq h
  let D : Divisor K F := ∑ i, Finsupp.single (v i) (1 : ℤ)
  have nonnegative : 0 ≤ D := Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.mpr zero_le_one
  refine (Submodule.eq_bot_iff _).mpr fun f hf => ?_
  by_contra nz
  obtain ⟨regular, bound⟩ := smul_mem_of_mem_lSpace hω (D := D) nonnegative hf nz
  let θ : regularDifferentials K F := ⟨f • ω, regular⟩
  have vanishes : E θ = E 0 := by
    rw [map_zero]
    funext j
    have lower : Finsupp.single (v j) (1 : ℤ) ≤ D :=
      Finset.single_le_sum (f := fun i => Finsupp.single (v i) (1 : ℤ))
        (fun _ _ => Finsupp.single_nonneg.mpr zero_le_one) (Finset.mem_univ j)
    have pos := (lower (v j)).trans (bound (v j))
    rw [Finsupp.single_eq_same] at pos
    exact (v j).evalAt_eq_zero_of_ord_pos
      ((v j).differentialCoeff_ne_zero (smul_ne_zero nz hω)) (zero_lt_one.trans_le pos)
  exact smul_ne_zero nz hω (congrArg Subtype.val (inj vanishes))

end Curve

end GeneralPositionProof

open GeneralPositionProof in
theorem exists_isUnit_det_evalAt_differentialCoeff
    {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)]
    {n : ℕ} (b : Module.Basis (Fin n) K ↥(regularDifferentials K F)) :
    ∃ v : Fin n → Place K F, Function.Injective v ∧
      IsUnit (Matrix.det (Matrix.of fun i j : Fin n =>
        (v j).evalAt ((v j).differentialCoeff (b i : Ω[F⁄K])))) ∧
      ∀ f : F,
        (∀ w : Place K F, -((∑ j, Finsupp.single (v j) (1 : ℤ) : Divisor K F) w) ≤ w.ord f) →
          ∃ c : K, f = algebraMap K F c := by
  obtain ⟨t, ht, fin⟩ := hfg
  have := essFiniteType_of_transcendental_of_finiteDimensional ht fin
  have : ∀ v : Place K F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  obtain ⟨rr, constants⟩ := PolarFinrank.rr_of_curve (K := K) (F := F)
  have := infinite_place (ell_zero_eq_one_of_constantsAreBase constants) ht
  obtain ⟨v, unit⟩ := exists_isUnit_det b
  refine ⟨v, injective_of_isUnit_det b unit, unit, fun f bound => ?_⟩
  let D : Divisor K F := ∑ i, Finsupp.single (v i) (1 : ℤ)
  have effective : 0 ≤ D := Finset.sum_nonneg fun _ _ => Finsupp.single_nonneg.mpr zero_le_one
  refine exists_eq_algebraMap_of_ell_eq_one effective ?_ (mem_lSpace_iff_ord.mpr (.inr bound))
  have genus_eq : genus K F = n :=
    (finite_and_finrank_regularDifferentials_eq_genus (K := K) (F := F)).2.symm.trans
      ((Module.finrank_eq_card_basis b).trans (Fintype.card_fin n))
  obtain ⟨ω, nz⟩ := exists_ne (0 : Ω[F⁄K])
  have dual : ell (canonicalDivisorOf nz - D) = 0 := by
    unfold D
    rw [ell, lSpace_eq_bot_of_isUnit_det b unit nz, finrank_bot]
  have formula := rr nz D
  rw [dual, genus_eq, show Divisor.degree D = n from degree_sum_single v] at formula
  omega

end AlgebraicCurve

end
