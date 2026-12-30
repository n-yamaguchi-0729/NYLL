/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
import Mathlib.RingTheory.Localization.Module
import Mathlib.Tactic.Choose
import StacksFrontier.RingTheory.Trace.Discriminant

/-!
# A denominator from a multiplication table

After scaling the generators, each multiplication table has entries over
the smaller polynomial ring. The generators form a common left eigenvector.
This gives monic equations even before independence has been established.
For a basis, the traces of products of the matrices compute a discriminant
over that same ring. The adjugate then clears the trace coordinates.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs.Place_exists_gram_denominator_of_mulTable

noncomputable section

open Polynomial IntermediateField

namespace mwGSolM

section chilane

variable {K₀ k F : Type*} [Field K₀] [Field k] [Field F] [Algebra K₀ k] [Algebra k F]

open scoped Matrix

private theorem powersAndRoot {R : Type*} [CommRing R] {n : ℕ}
    (φ : R →+* F) (M : Matrix (Fin n) (Fin n) R) (v : Fin n → F)
    (nz : ∃ i, v i ≠ 0) (z : F) (eigen : v ᵥ* M.map φ = z • v) :
    (∀ m : ℕ, v ᵥ* (M ^ m).map φ = z ^ m • v) ∧ M.charpoly.eval₂ φ z = 0 := by
  constructor
  · intro m
    change v ᵥ* (φ.mapMatrix (M ^ m)) = _
    rw [map_pow]
    induction m with
    | zero => rw [pow_zero, pow_zero, Matrix.vecMul_one, one_smul]
    | succ m ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul, ih, Matrix.smul_vecMul,
        RingHom.mapMatrix_apply, eigen, smul_smul, pow_succ]
  · obtain ⟨i, hi⟩ := nz
    rw [← Polynomial.eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly, ← Matrix.det_transpose]
    refine Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v := v) (i := i) ?_
      (mem_nonZeroDivisors_iff_ne_zero.mpr hi)
    rw [Matrix.mulVec_transpose, Matrix.vecMul_sub, eigen, sub_eq_zero, Matrix.scalar_apply]
    exact funext fun a => (Matrix.vecMul_diagonal v (fun _ => z) a).trans (mul_comm _ _)

private theorem scaledProducts {R : Type*} [CommRing R] {n : ℕ} (φ : R →+* F) (b : Fin n → F)
    (d : R) (A : Fin n → Matrix (Fin n) (Fin n) R)
    (table : ∀ i j, b i * b j * φ d = ∑ u, φ (A i u j) * b u) (i j : Fin n) :
    (φ d * b i) * (φ d * b j) = ∑ u, φ (A i u j) * (φ d * b u) := by
  calc
    _ = φ d * (b i * b j * φ d) := by ring
    _ = _ := by
      rw [table i j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem linearCombination {R : Type*} [CommRing R] {n : ℕ} (φ : R →+* F)
    (v : Fin n → F) (A : Fin n → Matrix (Fin n) (Fin n) R)
    (table : ∀ i j, v i * v j = ∑ u, φ (A i u j) * v u)
    (c : R) (a : Fin n → R) :
    ∃ M : Matrix (Fin n) (Fin n) R,
      v ᵥ* M.map φ = (φ c + ∑ i, φ (a i) * v i) • v := by
  let N := Matrix.of fun u j => ∑ i, a i * A i u j
  refine ⟨Matrix.diagonal (fun _ => c) + N, ?_⟩
  have diag : (Matrix.diagonal (fun _ : Fin n => c) + N).map φ =
      Matrix.diagonal (fun _ => φ c) + N.map φ := by
    ext i j
    rw [Matrix.map_apply, Matrix.add_apply, map_add, Matrix.add_apply, Matrix.map_apply]
    rcases eq_or_ne i j with rfl | ne
    · rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ ne, Matrix.diagonal_apply_ne _ ne, map_zero]
  rw [diag, Matrix.vecMul_add, add_smul]
  refine congrArg₂ (· + ·) (funext fun j =>
    (Matrix.vecMul_diagonal v (fun _ => φ c) j).trans (mul_comm _ _)) ?_
  funext j
  change ∑ u, v u * φ (∑ i, a i * A i u j) = (∑ i, φ (a i) * v i) * v j
  simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, table, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem mwALGM_exists_mulMatrix_chi {j : F} (hj : Transcendental k j)
    (n : ℕ) (b : Fin n → F)
    (hbsp : ∀ x : F, ∃ (q : Polynomial k) (c : Fin n → Polynomial k), q ≠ 0 ∧
      x * Polynomial.aeval j q = ∑ i : Fin n, Polynomial.aeval j (c i) * b i)
    (d : Polynomial K₀) (hd : d ≠ 0) (A : Fin n → Matrix (Fin n) (Fin n) (Polynomial K₀))
    (hmul : ∀ i i' : Fin n, b i * b i' * Polynomial.aeval j (d.map (algebraMap K₀ k))
      = ∑ i'' : Fin n, Polynomial.aeval j ((A i i'' i').map (algebraMap K₀ k)) * b i'')
    (c₀ : Polynomial K₀) (cc : Fin n → Polynomial K₀) :
    ∃ (M : Matrix (Fin n) (Fin n) (Polynomial K₀)) (χ : Polynomial (Polynomial K₀)),
      χ.Monic ∧
      (∀ (m : ℕ) (i : Fin n),
        (Polynomial.aeval j (c₀.map (algebraMap K₀ k))
            + ∑ i' : Fin n, Polynomial.aeval j ((cc i' * d).map (algebraMap K₀ k)) * b i') ^ m
          * (Polynomial.aeval j (d.map (algebraMap K₀ k)) * b i)
        = ∑ i' : Fin n, Polynomial.aeval j (((M ^ m) i' i).map (algebraMap K₀ k))
            * (Polynomial.aeval j (d.map (algebraMap K₀ k)) * b i')) ∧
      Polynomial.eval₂
        ((Polynomial.aeval j).toRingHom.comp (Polynomial.mapRingHom (algebraMap K₀ k)))
        (Polynomial.aeval j (c₀.map (algebraMap K₀ k))
          + ∑ i' : Fin n, Polynomial.aeval j ((cc i' * d).map (algebraMap K₀ k)) * b i') χ
      = 0 := by
  let φ := (aeval j).toRingHom.comp (Polynomial.mapRingHom (algebraMap K₀ k))
  let v (i : Fin n) := φ d * b i
  have nz : ∃ i, v i ≠ 0 := by
    have nd : φ d ≠ 0 := fun eq =>
      hj ⟨_, (Polynomial.map_ne_zero_iff (algebraMap K₀ k).injective).mpr hd, eq⟩
    obtain ⟨q, c, hq, rel⟩ := hbsp 1
    by_contra none
    have vanish (i : Fin n) : b i = 0 := by
      by_contra h
      exact none ⟨i, mul_ne_zero nd h⟩
    exact hj ⟨q, hq, by simpa only [vanish, mul_zero, Finset.sum_const_zero, one_mul] using rel⟩
  let z := φ c₀ + ∑ i, φ (cc i * d) * b i
  obtain ⟨M, hm⟩ := linearCombination φ v A (scaledProducts φ b d A hmul) c₀ cc
  have normalize : z = φ c₀ + ∑ i, φ (cc i) * v i := by
    simp only [z, v, map_mul, mul_assoc]
  have eq : v ᵥ* M.map φ = z • v := by rw [normalize]; exact hm
  obtain ⟨powers, root⟩ := powersAndRoot φ M v nz z eq
  refine ⟨M, M.charpoly, M.charpoly_monic, ?_, root⟩
  intro m i
  change z ^ m * v i = ∑ t, φ ((M ^ m) t i) * v t
  exact (congrFun (powers m) i).symm.trans
    (Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun t _ => mul_comm (v t) (φ ((M ^ m) t i)))

theorem mwALGM_isIntegral_form {j : F} (hj : Transcendental k j)
    (n : ℕ) (b : Fin n → F)
    (hbsp : ∀ x : F, ∃ (q : Polynomial k) (c : Fin n → Polynomial k), q ≠ 0 ∧
      x * Polynomial.aeval j q = ∑ i : Fin n, Polynomial.aeval j (c i) * b i)
    (d : Polynomial K₀) (hd : d ≠ 0) (A : Fin n → Matrix (Fin n) (Fin n) (Polynomial K₀))
    (hmul : ∀ i i' : Fin n, b i * b i' * Polynomial.aeval j (d.map (algebraMap K₀ k))
      = ∑ i'' : Fin n, Polynomial.aeval j ((A i i'' i').map (algebraMap K₀ k)) * b i'')
    (c₀ : Polynomial K₀) (cc : Fin n → Polynomial K₀) :
    IsIntegral (Algebra.adjoin k ({j} : Set F))
      (Polynomial.aeval j (c₀.map (algebraMap K₀ k))
        + ∑ i' : Fin n, Polynomial.aeval j ((cc i' * d).map (algebraMap K₀ k)) * b i') := by
  obtain ⟨_, p, mon, _, root⟩ := mwALGM_exists_mulMatrix_chi hj n b hbsp d hd A hmul c₀ cc
  let R := Algebra.adjoin k ({j} : Set F)
  let ψ : Polynomial K₀ →+* R :=
    ((aeval j).toRingHom.comp (Polynomial.mapRingHom (algebraMap K₀ k))).codRestrict R
      (fun q => by
        unfold R
        rw [Algebra.adjoin_singleton_eq_range_aeval]
        exact ⟨q.map (algebraMap K₀ k), rfl⟩)
  exact RingHom.IsIntegralElem.of_comp (f := ψ) (g := algebraMap R F) ⟨p, mon, root⟩

theorem mwALGM_isIntegral_j {j : F} :
    IsIntegral (Algebra.adjoin k ({j} : Set F)) j := by
  exact isIntegral_algebraMap (x := (⟨j, Algebra.self_mem_adjoin_singleton k j⟩ :
    Algebra.adjoin k ({j} : Set F)))

theorem mwALGM_isIntegral_db {j : F} (hj : Transcendental k j)
    (n : ℕ) (b : Fin n → F)
    (hbsp : ∀ x : F, ∃ (q : Polynomial k) (c : Fin n → Polynomial k), q ≠ 0 ∧
      x * Polynomial.aeval j q = ∑ i : Fin n, Polynomial.aeval j (c i) * b i)
    (d : Polynomial K₀) (hd : d ≠ 0) (A : Fin n → Matrix (Fin n) (Fin n) (Polynomial K₀))
    (hmul : ∀ i i' : Fin n, b i * b i' * Polynomial.aeval j (d.map (algebraMap K₀ k))
      = ∑ i'' : Fin n, Polynomial.aeval j ((A i i'' i').map (algebraMap K₀ k)) * b i'') :
    ∀ i : Fin n, IsIntegral (Algebra.adjoin k ({j} : Set F))
      (Polynomial.aeval j (d.map (algebraMap K₀ k)) * b i) := by
  intro i
  have integral := mwALGM_isIntegral_form hj n b hbsp d hd A hmul 0 (Pi.single i 1)
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun t _ ne => by
    rw [Pi.single_eq_of_ne ne, zero_mul, Polynomial.map_zero, map_zero, zero_mul]),
    Pi.single_eq_same, one_mul, Polynomial.map_zero, map_zero, zero_add] at integral
  exact integral

end chilane

section gstar

open IsDedekindDomain

open scoped IntermediateField.algebraAdjoinAdjoin

variable {K₀ k F : Type*} [Field K₀] [Field k] [Field F] [Algebra K₀ k] [Algebra k F]

theorem mwALGM_isPrincipalIdealRing_adjoin (j : F) :
    IsPrincipalIdealRing (Algebra.adjoin k ({j} : Set F)) := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  let e : k[X] →ₐ[k] F := aeval j
  exact IsPrincipalIdealRing.of_surjective e.rangeRestrict.toRingHom e.rangeRestrict_surjective

private theorem mwALGM_exists_basis {j : F} (hj : Transcendental k j) (n : ℕ) (b : Fin n → F)
    (hbli : ∀ c : Fin n → Polynomial k,
      (∑ i : Fin n, Polynomial.aeval j (c i) * b i) = 0 → ∀ i, c i = 0)
    (hbsp : ∀ x : F, ∃ (q : Polynomial k) (c : Fin n → Polynomial k), q ≠ 0 ∧
      x * Polynomial.aeval j q = ∑ i : Fin n, Polynomial.aeval j (c i) * b i) :
    ∃ bE : Module.Basis (Fin n) (IntermediateField.adjoin k ({j} : Set F)) F, ⇑bE = b := by
  let E := k⟮j⟯
  have coordinates : ∀ z : Algebra.adjoin k ({j} : Set F), ∃ q : k[X], aeval j q = (z : F) := by
    intro z
    have incl : Algebra.adjoin k ({j} : Set F) ≤ (aeval j : k[X] →ₐ[k] F).range :=
      (Algebra.adjoin_singleton_eq_range_aeval k j).le
    exact incl z.property
  have independent : LinearIndependent E b := by
    apply (LinearIndependent.iff_fractionRing (Algebra.adjoin k ({j} : Set F)) E).mp
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    choose q hq using fun u => coordinates (c u)
    have relation : ∑ u, aeval j (q u) * b u = 0 := by
      simp only [hq]
      exact hc
    apply Subtype.ext
    rw [← hq i, hbli q relation i, map_zero]
    rfl
  have mem (q : k[X]) : aeval j q ∈ E := by
    apply IntermediateField.algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨q, rfl⟩
  have spans : ⊤ ≤ Submodule.span E (Set.range b) := by
    intro x _
    obtain ⟨q, c, hq, hx⟩ := hbsp x
    let a : E := ⟨aeval j q, mem q⟩
    have nz : a ≠ 0 := fun eq => hj ⟨q, hq, congrArg Subtype.val eq⟩
    have span : a • x ∈ Submodule.span E (Set.range b) := by
      change aeval j q * x ∈ _
      rw [mul_comm, hx]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ (⟨_, mem (c i)⟩ : E) (Submodule.subset_span ⟨i, rfl⟩)
    exact (inv_smul_smul₀ nz x) ▸ (Submodule.smul_mem _ a⁻¹ span)
  exact ⟨Module.Basis.mk independent spans, by rw [Module.Basis.coe_mk]⟩

open scoped Matrix

private theorem matrixOfTraces {R E : Type*} [CommRing R] [Field E] [Algebra E F]
    {n : ℕ} (B : Module.Basis (Fin n) E F) (ψ : R →+* E)
    (A : Fin n → Matrix (Fin n) (Fin n) R)
    (mul : ∀ i j, B i * B j = ∑ u, ψ (A i u j) • B u) :
    ∃ G : Matrix (Fin n) (Fin n) R, ψ.mapMatrix G = Algebra.traceMatrix E B := by
  have regular (i : Fin n) : Algebra.leftMulMatrix B (B i) = ψ.mapMatrix (A i) := by
    ext u j
    rw [Algebra.leftMulMatrix_eq_repr_mul, mul]
    exact congrFun (B.repr_sum_self (fun t => ψ (A i t j))) u
  refine ⟨Matrix.of fun i j => Matrix.trace (A i * A j), ?_⟩
  ext i j
  rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Algebra.trace_eq_matrix_trace B,
    map_mul, regular, regular, ← map_mul]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.trace,
    Matrix.diag_apply, map_sum]

private theorem solveTrace {E R : Type*} [CommRing R] [Field E] [Algebra E F]
    {n : ℕ} (B : Module.Basis (Fin n) E F) (ψ : R →+* E)
    (G : Matrix (Fin n) (Fin n) R) (matrix : ψ.mapMatrix G = Algebra.traceMatrix E B)
    (x : F) (p : Fin n → E) (tr : ∀ i, p i = Algebra.trace E F (x * B i)) :
    ψ G.det • x = ∑ i, ((ψ.mapMatrix G.adjugate) *ᵥ p) i • B i := by
  have sys : p = ψ.mapMatrix G *ᵥ B.equivFun x := by
    rw [matrix, Algebra.traceMatrix_of_basis_mulVec]
    exact funext tr
  rw [sys, Matrix.mulVec_mulVec, ← map_mul, Matrix.adjugate_mul, RingHom.mapMatrix_apply]
  have diag : (G.det • (1 : Matrix (Fin n) (Fin n) R)).map ψ =
      ψ G.det • (1 : Matrix (Fin n) (Fin n) E) := by
    ext i j
    rw [Matrix.smul_one_eq_diagonal, Matrix.smul_one_eq_diagonal, Matrix.map_apply]
    rcases eq_or_ne i j with rfl | ne
    · rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ ne, Matrix.diagonal_apply_ne _ ne, map_zero]
  rw [diag, Matrix.smul_mulVec, Matrix.one_mulVec, ← map_smul, B.sum_equivFun]

private theorem mwALGM_gram_denom {j : F} (hj : Transcendental k j)
    [FiniteDimensional (IntermediateField.adjoin k ({j} : Set F)) F]
    [Algebra.IsSeparable (IntermediateField.adjoin k ({j} : Set F)) F]
    (n : ℕ) (b : Fin n → F)
    (hbli : ∀ c : Fin n → Polynomial k,
      (∑ i : Fin n, Polynomial.aeval j (c i) * b i) = 0 → ∀ i, c i = 0)
    (hbsp : ∀ x : F, ∃ (q : Polynomial k) (c : Fin n → Polynomial k), q ≠ 0 ∧
      x * Polynomial.aeval j q = ∑ i : Fin n, Polynomial.aeval j (c i) * b i)
    (d : Polynomial K₀) (hd : d ≠ 0) (A : Fin n → Matrix (Fin n) (Fin n) (Polynomial K₀))
    (hmul : ∀ i i' : Fin n, b i * b i' * Polynomial.aeval j (d.map (algebraMap K₀ k))
      = ∑ i'' : Fin n, Polynomial.aeval j ((A i i'' i').map (algebraMap K₀ k)) * b i'') :
    ∃ Δ : Polynomial K₀, Δ ≠ 0 ∧ ∀ x : F, IsIntegral (Algebra.adjoin k ({j} : Set F)) x →
      ∃ c : Fin n → Polynomial k,
        Polynomial.aeval j (Δ.map (algebraMap K₀ k)) * x
          = ∑ i : Fin n, Polynomial.aeval j (c i)
              * (Polynomial.aeval j (d.map (algebraMap K₀ k)) * b i) := by
  classical
  let E := k⟮j⟯
  let R := Algebra.adjoin k ({j} : Set F)
  have : IsPrincipalIdealRing R := mwALGM_isPrincipalIdealRing_adjoin j
  have : IsNormalDomain R := ⟨inferInstance, inferInstance⟩
  let ρ := Polynomial.mapRingHom (algebraMap K₀ k)
  let φ := (aeval j).toRingHom.comp ρ
  let e : E := ⟨j, IntermediateField.mem_adjoin_simple_self k j⟩
  let f : k[X] →+* E := (aeval e).toRingHom
  have val (p : k[X]) : (f p : F) = aeval j p := (Polynomial.aeval_algebraMap_apply F e p).symm
  let ψ := f.comp ρ
  have coe (p : K₀[X]) : (ψ p : F) = φ p := val (ρ p)
  have nd : ψ d ≠ 0 := by
    intro eq
    apply hj
    refine ⟨d.map (algebraMap K₀ k),
      (Polynomial.map_ne_zero_iff (algebraMap K₀ k).injective).mpr hd,
      ?_⟩
    exact (coe d).symm.trans (congrArg Subtype.val eq)
  obtain ⟨basis, hb⟩ := mwALGM_exists_basis hj n b hbli hbsp
  let B := basis.unitsSMul (fun _ => Units.mk0 _ nd)
  have scaled (i : Fin n) : B i = φ d * b i := by
    unfold B
    rw [Module.Basis.unitsSMul_apply, Units.smul_def, hb]
    exact congrArg (· * b i) (coe d)
  have integral (i : Fin n) : IsIntegral R (B i) := by
    rw [scaled]
    exact mwALGM_isIntegral_db hj n b hbsp d hd A hmul i
  have products (i j : Fin n) : B i * B j = ∑ u, ψ (A i u j) • B u := by
    simp only [scaled, IntermediateField.smul_def, smul_eq_mul, coe]
    exact scaledProducts φ b d A hmul i j
  obtain ⟨G, matrix⟩ := matrixOfTraces B ψ A products
  obtain ⟨D, nonzero, discr⟩ :=
    Stacks.Trace.exists_ne_zero_algebraMap_eq_discr R E F B integral
  have ndet : G.det ≠ 0 := by
    intro zero
    apply nonzero
    apply IsFractionRing.injective R E
    rw [discr, Algebra.discr_def, ← matrix, ← RingHom.map_det, zero, map_zero, map_zero]
  refine ⟨G.det, ndet, ?_⟩
  intro x hx
  have lift (i : Fin n) : ∃ q : k[X], f q = Algebra.trace E F (x * B i) := by
    have ht := Algebra.isIntegral_trace (L := E) (hx.mul (integral i))
    obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral ht
    have mem : (r : F) ∈ Algebra.adjoin k ({j} : Set F) := r.property
    obtain ⟨q, hq⟩ := (Algebra.adjoin_singleton_eq_range_aeval k j).le mem
    refine ⟨q, ?_⟩
    rw [← hr]
    exact Subtype.ext ((val q).trans hq)
  choose q hq using lift
  let c (i : Fin n) := ∑ u, ρ (G.adjugate i u) * q u
  have entry (i : Fin n) : f (c i) = ((ψ.mapMatrix G.adjugate) *ᵥ (f ∘ q)) i := by
    unfold c
    rw [map_sum]
    exact Finset.sum_congr rfl fun _ _ => map_mul f _ _
  refine ⟨c, ?_⟩
  change φ G.det * x = ∑ i, aeval j (c i) * (φ d * b i)
  rw [← coe G.det]
  refine (solveTrace B ψ G matrix x (f ∘ q) hq).trans ?_
  exact Finset.sum_congr rfl fun i _ => by
    rw [← entry i, IntermediateField.smul_def, smul_eq_mul, val, scaled]

end gstar

end mwGSolM

theorem _root_.AlgebraicCurve.Place.exists_gram_denominator_of_mulTable
    {K₀ k F : Type*} [Field K₀] [Field k] [Field F] [Algebra K₀ k] [Algebra k F]
    {j : F} (hj : Transcendental k j)
    [FiniteDimensional (IntermediateField.adjoin k ({j} : Set F)) F]
    [Algebra.IsSeparable (IntermediateField.adjoin k ({j} : Set F)) F]
    (n : ℕ) (b : Fin n → F)
    (hbli : ∀ c : Fin n → Polynomial k,
      (∑ i : Fin n, Polynomial.aeval j (c i) * b i) = 0 → ∀ i, c i = 0)
    (hbsp : ∀ x : F, ∃ (q : Polynomial k) (c : Fin n → Polynomial k), q ≠ 0 ∧
      x * Polynomial.aeval j q = ∑ i : Fin n, Polynomial.aeval j (c i) * b i)
    (d : Polynomial K₀) (hd : d ≠ 0) (A : Fin n → Matrix (Fin n) (Fin n) (Polynomial K₀))
    (hmul : ∀ i i' : Fin n, b i * b i' * Polynomial.aeval j (d.map (algebraMap K₀ k))
      = ∑ i'' : Fin n, Polynomial.aeval j ((A i i'' i').map (algebraMap K₀ k)) * b i'') :
    ∃ Δ : Polynomial K₀, Δ ≠ 0 ∧ ∀ x : F, IsIntegral (Algebra.adjoin k ({j} : Set F)) x →
      ∃ c : Fin n → Polynomial k,
        Polynomial.aeval j (Δ.map (algebraMap K₀ k)) * x
          = ∑ i : Fin n, Polynomial.aeval j (c i)
              * (Polynomial.aeval j (d.map (algebraMap K₀ k)) * b i) :=
  by
    exact mwGSolM.mwALGM_gram_denom hj n b hbli hbsp d hd A hmul

end
end AlgebraicCurves.Places.Proofs.Place_exists_gram_denominator_of_mulTable
end ProofImplementation
