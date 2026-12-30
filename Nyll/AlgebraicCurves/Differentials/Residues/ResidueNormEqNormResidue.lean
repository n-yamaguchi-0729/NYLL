/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Nyll.AlgebraicCurves.FunctionFields.Constants.FinrankAlongEqTraceEqConstantExtensionAlgClosed
public import Nyll.AlgebraicCurves.Places.Rational.ResidueEvaluation
public import StacksFrontier.RingTheory.Valuation.TranscendentalResidueRatio

/-! # Norms under specialization of a rational function field

Normalize a column together with the scalar 1 by a common divisor. A
basis after specialization forces the normalized scalar to be a unit.
This yields a matrix over the valuation ring whose two images compute
both norms. The comparison of bases comes from tensor base change.
-/

public section

open scoped Polynomial TensorProduct nonZeroDivisors
open AlgebraicCurve

namespace AlgebraicCurves.Differentials.Residues.Proofs.Residue_norm_eq_norm_residue_of_retraction
namespace DeuringNormResidue

private theorem normalize {M ι : Type*} [Field M] [Finite ι]
    (V : ValuationSubring M) (c : ι → M) :
    ∃ (a : V) (b : ι → V), (∀ i, (b i : M) = a * c i) ∧
      (a = 1 ∨ ∃ i, b i = 1) := by
  classical
  let := Fintype.ofFinite ι
  let f : Option ι → M := fun i => i.elim 1 c
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite V⁰ f
  choose r hr using hd
  have val (i : Option ι) : (r i : M) = (d.val : M) * f i := by
    change algebraMap V M (r i) = algebraMap V M d.val * f i
    rw [← Algebra.smul_def]
    exact hr i
  obtain ⟨j, _, divides⟩ := ValuationRing.exists_dvd_forall_of_finset Finset.univ
    (Finset.univ_nonempty : (Finset.univ : Finset (Option ι)).Nonempty) r
  choose q hq using fun i => divides i (Finset.mem_univ i)
  have n : r j ≠ 0 := by
    intro bad
    have h := val none
    rw [hq, bad, zero_mul, show f none = 1 from rfl, mul_one] at h
    exact (mem_nonZeroDivisors_iff_ne_zero.mp d.property) (Subtype.ext h.symm)
  have one : q j = 1 := mul_left_cancel₀ n ((hq j).symm.trans (mul_one _).symm)
  refine ⟨q none, fun i => q (some i), fun i => ?_, ?_⟩
  · have nz : (r j : M) ≠ 0 := fun h => n (Subtype.ext h)
    apply mul_left_cancel₀ nz
    rw [← mul_assoc, ← MulMemClass.coe_mul, ← MulMemClass.coe_mul, ← hq, ← hq,
      val, val, show f none = 1 from rfl, mul_one, show f (some i) = c i from rfl]
  · cases j with
    | none => exact .inl one
    | some i => exact .inr ⟨i, one⟩

section Matrix

variable {k F M L ι : Type*} [Field k] [Field F] [Field M] [Field L]
    [Algebra k F] [Algebra M L] [Fintype ι] (O : ValuationSubring L) (ρ : O →+* F)
    (ker : RingHom.ker ρ = IsLocalRing.maximalIdeal O)
    (land : ∀ z : O, (z : L) ∈ (algebraMap M L).range → ρ z ∈ (algebraMap k F).range)
    (B : Module.Basis ι k F) (u : ι → O) (red : ∀ i, ρ (u i) = B i)

include land in
private theorem reduction (x : O) (r : ι → O) (hr : ∀ i, (r i : L) ∈ (algebraMap M L).range)
    (eq : ∑ i, r i * u i = x) :
    ∃ t : ι → k, (∀ j, algebraMap k F (t j) = ρ (r j)) ∧ ρ x = ∑ j, t j • ρ (u j) := by
  choose t ht using fun j => land (r j) (hr j)
  refine ⟨t, ht, ?_⟩
  rw [← eq, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, ← ht, Algebra.smul_def]

include ker land in
/-- If the reductions are independent, every integral linear combination
has integral coefficients, even if the family does not span. -/
theorem integral_column (indep : LinearIndependent k (fun i => ρ (u i))) (x : O) (c : ι → M)
    (eq : ∑ i, c i • (u i : L) = (x : L)) :
    ∃ r : ι → O, (∀ i, (r i : L) = algebraMap M L (c i)) ∧ ∑ i, r i * u i = x := by
  let V := O.comap (algebraMap M L)
  let h := O.comapHom (algebraMap M L)
  obtain ⟨a, b, coeff, one⟩ := normalize V c
  have scaled (i : ι) : (h (b i) : L) = (h a : L) * algebraMap M L (c i) := by
    change algebraMap M L (b i) = algebraMap M L a * _
    rw [coeff, map_mul]
  have unit : IsUnit (h a) := by
    rcases one with rfl | ⟨i, hi⟩
    · rw [map_one]
      exact isUnit_one
    have sum : ∑ j, h (b j) * u j = h a * x := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, ← eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MulMemClass.coe_mul, scaled, mul_assoc, Algebra.smul_def]
    obtain ⟨t, ht, expansion⟩ := reduction O ρ land u (h a * x) (fun j => h (b j))
      (fun j => ⟨b j, rfl⟩) sum
    by_contra bad
    have zero : ρ (h a) = 0 := by
      rw [← RingHom.mem_ker, ker]
      exact (IsLocalRing.mem_maximalIdeal _).mpr bad
    rw [map_mul, zero, zero_mul] at expansion
    have test := ht i
    rw [Fintype.linearIndependent_iff.mp indep t expansion.symm i, map_zero,
      hi, map_one, map_one] at test
    exact zero_ne_one test
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp unit
  let r (i : ι) := h (b i) * w
  have val (i : ι) : (r i : L) = algebraMap M L (c i) := by
    change ((h (b i) * w : O) : L) = _
    rw [MulMemClass.coe_mul, scaled, mul_comm (h a : L), mul_assoc,
      ← MulMemClass.coe_mul, hw, OneMemClass.coe_one, mul_one]
  refine ⟨r, val, ?_⟩
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum, ← eq]
  exact Finset.sum_congr rfl fun i _ => by rw [MulMemClass.coe_mul, val, Algebra.smul_def]

omit [Fintype ι] in
include ker land red in
theorem norm_on_basis [Finite ι] (β : Module.Basis ι M L) (lift : ∀ i, (u i : L) = β i) (g : O) :
    ∃ h : algebraMap M L (Algebra.norm M (g : L)) ∈ O,
      ρ ⟨_, h⟩ = algebraMap k F (Algebra.norm k (ρ g)) := by
  classical
  let := Fintype.ofFinite ι
  have indep : LinearIndependent k (fun i => ρ (u i)) := by
    simp only [red]
    exact B.linearIndependent
  have column (j : ι) := integral_column O ρ ker land u indep (g * u j)
    (fun i => Algebra.leftMulMatrix β (g : L) i j) (by
      simp only [Algebra.leftMulMatrix_eq_repr_mul, lift, MulMemClass.coe_mul, β.sum_repr])
  choose r hr sums using column
  let T : Matrix ι ι O := Matrix.of fun i j => r j i
  have upstairs : O.subtype.mapMatrix T =
      (algebraMap M L).mapMatrix (Algebra.leftMulMatrix β (g : L)) := by
    ext i j
    exact hr j i
  have downstairs : ρ.mapMatrix T =
      (algebraMap k F).mapMatrix (Algebra.leftMulMatrix B (ρ g)) := by
    ext i j
    obtain ⟨t, ht, expansion⟩ := reduction O ρ land u (g * u j) (r j)
      (fun k => ⟨_, (hr j k).symm⟩) (sums j)
    simp only [map_mul, red] at expansion
    change ρ (r j i) = algebraMap k F (Algebra.leftMulMatrix B (ρ g) i j)
    rw [Algebra.leftMulMatrix_eq_repr_mul, expansion, congr_fun (B.repr_sum_self t) i, ht]
  have value : algebraMap M L (Algebra.norm M (g : L)) = O.subtype T.det := by
    rw [Algebra.norm_eq_matrix_det β, RingHom.map_det, RingHom.map_det, upstairs]
  have mem : algebraMap M L (Algebra.norm M (g : L)) ∈ O := value.symm ▸ T.det.property
  refine ⟨mem, ?_⟩
  rw [show (⟨_, mem⟩ : O) = T.det from Subtype.ext value, RingHom.map_det, downstairs,
    ← RingHom.map_det, Algebra.norm_eq_matrix_det B]

end Matrix

variable {K F E FE : Type*} [Field K] [Field F] [Field E] [Field FE]
    [Algebra K F] [Algebra E FE] [Algebra K E] [Algebra F FE] [Algebra K FE]
    [IsScalarTower K E FE] [IsScalarTower K F FE]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [Algebra (RatFunc E) FE] [IsScalarTower E (RatFunc E) FE]

theorem algebraMap_polynomial_map
    (hX : algebraMap (RatFunc E) FE RatFunc.X = algebraMap F FE (algebraMap (RatFunc K) F
      RatFunc.X))
    (p : K[X]) :
    algebraMap (RatFunc E) FE (algebraMap E[X] (RatFunc E) (p.map (algebraMap K E))) =
      algebraMap F FE (algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) p)) := by
  let j := (algebraMap F FE).comp (algebraMap (RatFunc K) F)
  have constants (a : K) : j (algebraMap K (RatFunc K) a) =
      algebraMap (RatFunc E) FE (algebraMap E (RatFunc E) (algebraMap K E a)) := by
    unfold j
    rw [RingHom.comp_apply,
      ← IsScalarTower.algebraMap_apply K (RatFunc K) F, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply E (RatFunc E) FE, ← IsScalarTower.algebraMap_apply]
  rw [← RatFunc.aeval_X_left_eq_algebraMap p]
  exact (ValuationSubring.eval₂_eq_ratFunc (algebraMap K (RatFunc K)) RatFunc.X j
    (algebraMap K E) (algebraMap (RatFunc E) FE) constants hX.symm p).symm

variable (hX : algebraMap (RatFunc E) FE RatFunc.X =
    algebraMap F FE (algebraMap (RatFunc K) F RatFunc.X))

include hX in
theorem exists_basis_algebraMap [IsAlgClosed K]
    (full : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    {ι : Type*} [Finite ι] (b : Module.Basis ι (RatFunc K) F) :
    ∃ β : Module.Basis ι (RatFunc E) FE, ∀ i, β i = algebraMap F FE (b i) := by
  have : FiniteDimensional (RatFunc K) F := Module.Finite.of_basis b
  let p := (algebraMap E[X] (RatFunc E)).comp (Polynomial.mapRingHom (algebraMap K E))
  have good : K[X]⁰ ≤ (RatFunc E)⁰.comap p := by
    intro x hx
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (RatFunc.algebraMap_ne_zero
      ((Polynomial.map_ne_zero_iff (algebraMap K E).injective).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp hx)))
  let j := RatFunc.liftRingHom p good
  let : Algebra (RatFunc K) (RatFunc E) := j.toAlgebra
  have : IsScalarTower K E (RatFunc E) := by
    exact IsScalarTower.of_algebraMap_eq (R := K) (S := E) (A := RatFunc E) fun _ => rfl
  have : IsScalarTower K (RatFunc K) (RatFunc E) := by
    refine IsScalarTower.of_algebraMap_eq (R := K) (S := RatFunc K) (A := RatFunc E) ?_
    intro x
    change algebraMap E (RatFunc E) (algebraMap K E x) = RatFunc.liftRingHom p good _
    rw [RatFunc.algebraMap_eq_C, RatFunc.algebraMap_eq_C, RatFunc.liftRingHom_C]
    simp only [p, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C,
      RatFunc.algebraMap_C]
  let : Algebra (RatFunc K) FE := ((algebraMap F FE).comp (algebraMap (RatFunc K) F)).toAlgebra
  have : IsScalarTower (RatFunc K) F FE := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower (RatFunc K) (RatFunc E) FE := by
    apply IsScalarTower.of_algebraMap_eq
    intro x
    change algebraMap F FE (algebraMap (RatFunc K) F x) =
      algebraMap (RatFunc E) FE (RatFunc.liftRingHom p good x)
    induction x using RatFunc.induction_on with
    | f r s _ =>
      rw [RatFunc.liftRingHom_apply_div, map_div₀, map_div₀, map_div₀]
      exact congrArg₂ (· / ·) (algebraMap_polynomial_map hX r).symm
        (algebraMap_polynomial_map hX s).symm
  have gen : IntermediateField.adjoin E (Set.range j) = ⊤ := by
    apply top_unique
    rw [← RatFunc.adjoin_X (K := E)]
    apply IntermediateField.adjoin_simple_le_iff.mpr
    apply IntermediateField.subset_adjoin E (Set.range j)
    refine ⟨RatFunc.X, ?_⟩
    rw [show j = RatFunc.liftRingHom p good from rfl, RatFunc.liftRingHom_X]
    simp only [p, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X,
      RatFunc.algebraMap_X]
  have dim : FiniteDimensional (IntermediateField.adjoin K
      ({RatFunc.X} : Set (RatFunc K))) (RatFunc K) := by
    rw [RatFunc.adjoin_X]
    exact FiniteDimensional.of_finrank_pos
      (by rw [IntermediateField.finrank_top]; exact Nat.one_pos)
  obtain ⟨e, unit⟩ := exists_constantExtension_tensor_equiv
    (K := K) (F := RatFunc K) (FE := RatFunc E)
    ⟨RatFunc.X, RatFunc.transcendental_X, dim⟩ ⟨RatFunc.X, RatFunc.transcendental_X⟩ gen full
  refine ⟨(b.baseChange (RatFunc E)).map e.toLinearEquiv, fun i => ?_⟩
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
  exact unit _

include hX in
private theorem rational_reduction (A : ValuationSubring E)
    (hKA : ∀ k : K, algebraMap K E k ∈ A)
    (hArat : ∀ a : E, a ∈ A → ∃ k : K, A.valuation (a - algebraMap K E k) < 1)
    (O : ValuationSubring FE) (ρ : O →+* F)
    (hO : ∀ c : E, algebraMap E FE c ∈ O ↔ c ∈ A)
    (hker : RingHom.ker ρ = IsLocalRing.maximalIdeal O)
    (hρ : ∀ f : F, ∃ h : algebraMap F FE f ∈ O, ρ ⟨algebraMap F FE f, h⟩ = f)
    (G : O) (hG : (G : FE) ∈ (algebraMap (RatFunc E) FE).range) :
    ρ G ∈ (algebraMap (RatFunc K) F).range := by
  obtain ⟨m, hm⟩ := hG
  by_cases zero : ρ G = 0
  · exact ⟨0, (map_zero _).trans zero.symm⟩
  choose integral sectionEq using (show ∀ f : F, ∃ h : algebraMap F FE f ∈ O,
    ρ ⟨algebraMap F FE f, h⟩ = f from hρ)
  let c : A →+* O := ((algebraMap E FE).comp A.subtype).codRestrict O.toSubring
    (fun a => (hO a).mpr a.property)
  have loc := ValuationSubring.isLocalHom_of_extension (algebraMap E FE) hO c (fun _ => rfl)
  let z := algebraMap (RatFunc K) F RatFunc.X
  let t : O := ⟨algebraMap F FE z, integral z⟩
  let i := Polynomial.eval₂RingHom c t
  let σ := A.constantResidueRetraction hKA hArat
  have above (p : A[X]) : (i p : FE) =
      algebraMap (RatFunc E) FE (algebraMap E[X] (RatFunc E) (p.map (algebraMap A E))) :=
    ValuationSubring.eval₂_eq_ratFunc c t O.subtype (algebraMap A E) (algebraMap (RatFunc E) FE)
      (fun a => IsScalarTower.algebraMap_apply E (RatFunc E) FE a) hX.symm p
  have below (p : A[X]) : ρ (i p) =
      algebraMap (RatFunc K) F (algebraMap K[X] (RatFunc K) (p.map σ)) := by
    refine ValuationSubring.eval₂_eq_ratFunc c t ρ σ (algebraMap (RatFunc K) F) ?_
      (sectionEq z) p
    intro a
    rw [← IsScalarTower.algebraMap_apply]
    refine ValuationSubring.residue_eq_constant A hKA hArat c loc ρ hker (algebraMap K F)
      (fun x => ?_) a
    refine (congrArg ρ (show c ⟨_, hKA x⟩ = ⟨_, integral (algebraMap K F x)⟩ from
      Subtype.ext ?_)).trans (sectionEq _)
    change algebraMap E FE (algebraMap K E x) = algebraMap F FE (algebraMap K F x)
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  obtain ⟨p, q, _, nq, ratio⟩ := A.exists_primitive_fraction (algebraMap (RatFunc E) FE)
    (fun a => by rw [← IsScalarTower.algebraMap_apply]; exact hO a)
    i above ρ hker σ (algebraMap (RatFunc K) F) below m G hm.symm zero
  have eq := congrArg ρ ratio
  rw [map_mul, below, below] at eq
  refine ⟨algebraMap K[X] (RatFunc K) (p.map σ) / algebraMap K[X] (RatFunc K) (q.map σ), ?_⟩
  rw [map_div₀]
  exact ((eq_div_iff ((map_ne_zero _).mpr (RatFunc.algebraMap_ne_zero nq))).mpr eq).symm

include hX in
theorem residue_norm_eq_norm_residue [IsAlgClosed K] [FiniteDimensional (RatFunc K) F]
    (hgen : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    (A : ValuationSubring E)
    (hKA : ∀ k : K, algebraMap K E k ∈ A)
    (hArat : ∀ a : E, a ∈ A → ∃ k : K, A.valuation (a - algebraMap K E k) < 1)
    (O : ValuationSubring FE) (ρ : O →+* F)
    (hO : ∀ c : E, algebraMap E FE c ∈ O ↔ c ∈ A)
    (hker : RingHom.ker ρ = IsLocalRing.maximalIdeal O)
    (hρ : ∀ f : F, ∃ h : algebraMap F FE f ∈ O, ρ ⟨algebraMap F FE f, h⟩ = f)
    (g : O) :
    ∃ h : algebraMap (RatFunc E) FE (Algebra.norm (RatFunc E) (g : FE)) ∈ O,
      ρ ⟨_, h⟩ = algebraMap (RatFunc K) F (Algebra.norm (RatFunc K) (ρ g)) := by
  let b := Module.finBasis (RatFunc K) F
  obtain ⟨β, hb⟩ := exists_basis_algebraMap hX hgen b
  choose integral sectionEq using (show ∀ f : F, ∃ h : algebraMap F FE f ∈ O,
    ρ ⟨algebraMap F FE f, h⟩ = f from hρ)
  exact norm_on_basis O ρ hker (rational_reduction hX A hKA hArat O ρ hO hker hρ) b
    (fun i => ⟨_, integral (b i)⟩) (fun i => sectionEq (b i)) β (fun i => (hb i).symm) g

end DeuringNormResidue

open DeuringNormResidue in
theorem _root_.AlgebraicCurve.residue_norm_eq_norm_residue_of_retraction
    (K F E FE : Type*) [Field K] [Field F] [Field E] [Field FE] [Algebra K F] [Algebra E FE]
    [Algebra K E] [Algebra F FE] [Algebra K FE] [IsScalarTower K E FE] [IsScalarTower K F FE]
    [IsAlgClosed K] [CharZero K]
    (_hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional (IntermediateField.adjoin K ({x} : Set
      F)) F)
    (_hfgE : ∃ x : FE, Transcendental E x ∧
      FiniteDimensional (IntermediateField.adjoin E ({x} : Set FE)) FE)
    (hgen : IntermediateField.adjoin E (Set.range (algebraMap F FE)) = ⊤)
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F] [FiniteDimensional (RatFunc K) F]
    [Algebra (RatFunc E) FE] [IsScalarTower E (RatFunc E) FE] [FiniteDimensional (RatFunc E) FE]
    (hX : algebraMap (RatFunc E) FE RatFunc.X = algebraMap F FE (algebraMap (RatFunc K) F
      RatFunc.X))
    (A : ValuationSubring E)
    (hKA : ∀ k : K, algebraMap K E k ∈ A)
    (hArat : ∀ a : E, a ∈ A → ∃ k : K, A.valuation (a - algebraMap K E k) < 1)
    (O : ValuationSubring FE) (ρ : O →+* F)
    (hO : ∀ c : E, algebraMap E FE c ∈ O ↔ c ∈ A)
    (hker : RingHom.ker ρ = IsLocalRing.maximalIdeal O)
    (hρ : ∀ f : F, ∃ h : algebraMap F FE f ∈ O, ρ ⟨algebraMap F FE f, h⟩ = f)
    (g : O) (_hg : ρ g ≠ 0) :
    ∃ h : algebraMap (RatFunc E) FE (Algebra.norm (RatFunc E) (g : FE)) ∈ O,
      ρ ⟨_, h⟩ = algebraMap (RatFunc K) F (Algebra.norm (RatFunc K) (ρ g)) := by
  exact residue_norm_eq_norm_residue hX hgen A hKA hArat O ρ hO hker hρ g

end AlgebraicCurves.Differentials.Residues.Proofs.Residue_norm_eq_norm_residue_of_retraction
