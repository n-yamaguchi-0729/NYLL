/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Nyll.AlgebraicCurves.Geometry.LocalCoboundarySmallExtension

/-!
# Correction at infinity

Reverse the entries in their individual degree windows. The rows of the
splitting matrix define characters on the reversed algebra. Interpolating
their values produces a generator modulo the parameter. Reversing the
local solution back in one common window gives the required degree bound.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Proofs.Exists_coboundary_at_infinity_of_smallExtension_of_split

open Polynomial

universe u v w w'

noncomputable section

namespace InfCobSol

open _root_.AlgebraicCurves.Geometry.Proofs
open Exists_local_coboundary_of_smallExtension_of_monogenic_fibre
open LocCobSol
open scoped LocCobSol LocCobSol.TAlg

open
  AlgebraicCurves.Geometry.Proofs.Exists_mul_eq_hochschild_coboundary_of_discr_ne_zero.GenH2Sol
  (pairSum)

section Twist

variable {S : Type*} [CommRing S] {N : ℕ} (d : Fin (N + 1) → ℕ)

theorem reflect_sum {ι : Type*} (s : Finset ι) (f : ι → S[X]) (M : ℕ) :
    reflect M (∑ i ∈ s, f i) = ∑ i ∈ s, reflect M (f i) := by
  let r : S[X] →+ S[X] := {
    toFun := reflect M
    map_zero' := reflect_zero
    map_add' := fun x y => reflect_add x y M }
  exact map_sum r f s

/-- Reflect each output coordinate in its own degree window. -/
def tw (D : ℕ) (Φ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → S[X]) :
    Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → S[X] :=
  fun i j => fun k => (Φ i j k).reflect (D + d i + d j - d k)

variable (hd0 : d 0 = 0) (hd : ∀ i, i ≠ 0 → d i = 1 ∨ d i = 2)

include hd0 hd in
theorem d_le_two (m : Fin (N + 1)) : d m ≤ 2 := by
  rcases eq_or_ne m 0 with rfl | h
  · exact hd0.le.trans (Nat.zero_le 2)
  · exact (hd m h).elim (fun e => e.le.trans (by decide)) Eq.le

include hd in
theorem one_le_d (m : Fin (N + 1)) (hm : m ≠ 0) : 1 ≤ d m := by
  exact (hd m hm).elim Eq.ge (fun e => (show 1 ≤ 2 by decide).trans e.ge)

theorem tw_comm (D : ℕ) (Φ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → S[X])
    (h : ∀ i j k, Φ i j k = Φ j i k) (i j k : Fin (N + 1)) : tw d D Φ i j k = tw d D Φ j i k := by
  exact congrArg₂ reflect (congrArg (· - d k) (Nat.add_right_comm D (d i) (d j))) (h i j k)

theorem reflect_term (DΦ DΨ : ℕ)
    (Φ Ψ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → S[X])
    (HΦ : ∀ i j k, (Φ i j k).natDegree ≤ DΦ + d i + d j - d k)
    (VΦ : ∀ i j k, d i + d j < d k → Φ i j k = 0)
    (HΨ : ∀ i j k, (Ψ i j k).natDegree ≤ DΨ + d i + d j - d k)
    (VΨ : ∀ i j k, d i + d j < d k → Ψ i j k = 0)
    (a b k c t : Fin (N + 1)) :
    reflect (DΦ + DΨ + (d a + d b + d c - d t)) (Φ a b k * Ψ k c t) =
      tw d DΦ Φ a b k * tw d DΨ Ψ k c t := by
  unfold tw
  rcases eq_or_ne (Φ a b k) 0 with z | nz
  · simp only [z, zero_mul, reflect_zero]
  rcases eq_or_ne (Ψ k c t) 0 with z' | nz'
  · simp only [z', mul_zero, reflect_zero]
  have u := not_lt.mp (mt (VΦ a b k) nz)
  have v := not_lt.mp (mt (VΨ k c t) nz')
  exact (congrArg (fun r => reflect r (Φ a b k * Ψ k c t))
    (show DΦ + DΨ + (d a + d b + d c - d t) =
      (DΦ + d a + d b - d k) + (DΨ + d k + d c - d t) by omega)).trans
    (reflect_mul _ _ (HΦ a b k) (HΨ k c t))

theorem reflect_P1 (DΦ DΨ : ℕ)
    (Φ Ψ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → S[X])
    (HΦ : ∀ i j k, (Φ i j k).natDegree ≤ DΦ + d i + d j - d k)
    (VΦ : ∀ i j k, d i + d j < d k → Φ i j k = 0)
    (HΨ : ∀ i j k, (Ψ i j k).natDegree ≤ DΨ + d i + d j - d k)
    (VΨ : ∀ i j k, d i + d j < d k → Ψ i j k = 0)
    (i j l m : Fin (N + 1)) :
    reflect (DΦ + DΨ + (d i + d j + d l - d m)) (∑ k, Φ i j k * Ψ k l m) =
      ∑ k, tw d DΦ Φ i j k * tw d DΨ Ψ k l m := by
  simp only [reflect_sum, reflect_term d DΦ DΨ Φ Ψ HΦ VΦ HΨ VΨ]

theorem reflect_P2 (DΦ DΨ : ℕ)
    (Φ Ψ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → S[X])
    (HΦ : ∀ i j k, (Φ i j k).natDegree ≤ DΦ + d i + d j - d k)
    (VΦ : ∀ i j k, d i + d j < d k → Φ i j k = 0)
    (HΨ : ∀ i j k, (Ψ i j k).natDegree ≤ DΨ + d i + d j - d k)
    (VΨ : ∀ i j k, d i + d j < d k → Ψ i j k = 0)
    (Ψc : ∀ i j k, Ψ i j k = Ψ j i k)
    (i j l m : Fin (N + 1)) :
    reflect (DΦ + DΨ + (d i + d j + d l - d m)) (∑ k, Φ j l k * Ψ i k m) =
      ∑ k, tw d DΦ Φ j l k * tw d DΨ Ψ i k m := by
  have rotate : d i + d j + d l = d j + d l + d i := by omega
  simp only [rotate, Ψc i, tw_comm d DΨ Ψ Ψc i]
  exact reflect_P1 d DΦ DΨ Φ Ψ HΦ VΦ HΨ VΨ j l i m

/-- The shared Hochschild differential over the polynomial ring. -/
def D2 (γ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → S[X])
    (φ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → S[X]) (i j l m : Fin (N + 1)) : S[X] :=
  Exists_mul_eq_hochschild_coboundary_of_discr_ne_zero.GenH2Sol.D2 γ φ i j l m

/-- Difference of the two adjacent contractions. -/
def _root_.InfCobSol.assoc (γ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → S[X]) (i j l m :
  Fin (N + 1)) : S[X] :=
  pairSum (γ i j) (fun k => γ k l m) - pairSum (γ j l) (fun k => γ i k m)

open _root_.InfCobSol
omit hd0 hd in
theorem reflect_assoc (Γ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → S[X])
    (H : ∀ i j k, (Γ i j k).natDegree ≤ 0 + d i + d j - d k)
    (V : ∀ i j k, d i + d j < d k → Γ i j k = 0) (Γc : ∀ i j k, Γ i j k = Γ j i k)
    (i j l m : Fin (N + 1)) :
    reflect (d i + d j + d l - d m) (assoc Γ i j l m) = assoc (tw d 0 Γ) i j l m := by
  simp only [assoc, pairSum, reflect_sub]
  simpa only [zero_add] using congrArg₂ (· - ·)
    (reflect_P1 d 0 0 Γ Γ H V H V i j l m) (reflect_P2 d 0 0 Γ Γ H V H V Γc i j l m)

omit hd0 hd in
theorem reflect_D2 (Dφ : ℕ) (Γ φ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → S[X])
    (H : ∀ i j k, (Γ i j k).natDegree ≤ 0 + d i + d j - d k)
    (V : ∀ i j k, d i + d j < d k → Γ i j k = 0) (Γc : ∀ i j k, Γ i j k = Γ j i k)
    (Hφ : ∀ i j k, (φ i j k).natDegree ≤ Dφ + d i + d j - d k)
    (Vφ : ∀ i j k, d i + d j < d k → φ i j k = 0) (φc : ∀ i j k, φ i j k = φ j i k)
    (i j l m : Fin (N + 1)) :
    reflect (Dφ + (d i + d j + d l - d m)) (D2 Γ φ i j l m) = D2 (tw d 0 Γ) (tw d Dφ φ) i j l m :=
      by
  unfold D2 Exists_mul_eq_hochschild_coboundary_of_discr_ne_zero.GenH2Sol.D2 pairSum
  simp only [reflect_sub, reflect_add]
  simpa only [zero_add, add_zero] using congrArg₂ (· - ·)
    (congrArg₂ (· + ·) (congrArg₂ (· - ·)
      (reflect_P2 d Dφ 0 φ Γ Hφ Vφ H V Γc i j l m)
      (reflect_P1 d 0 Dφ Γ φ H V Hφ Vφ i j l m))
      (reflect_P2 d 0 Dφ Γ φ H V Hφ Vφ φc i j l m))
    (reflect_P1 d Dφ 0 φ Γ Hφ Vφ H V i j l m)

theorem tw_map {R₂ : Type*} [CommRing R₂] (f : S →+* R₂) (D : ℕ)
    (Φ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → S[X]) (i j k : Fin (N + 1)) :
    (tw d D Φ i j k).map f = tw d D (fun i j k => (Φ i j k).map f) i j k := by
  exact (reflect_map f (Φ i j k) _).symm

theorem tw_tw (Φ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → S[X]) (i j k : Fin (N + 1)) :
    tw d 0 (tw d 0 Φ) i j k = Φ i j k := by
  exact Polynomial.reflect_reflect

theorem natDegree_tw_le (D : ℕ) (Φ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → S[X])
    (H : ∀ i j k, (Φ i j k).natDegree ≤ D + d i + d j - d k) (i j k : Fin (N + 1)) :
    (tw d D Φ i j k).natDegree ≤ D + d i + d j - d k := by
  exact natDegree_reflect_le.trans (max_le_iff.mpr ⟨le_rfl, H i j k⟩)

theorem tw_unit (hd0 : d 0 = 0) (_D : ℕ) (Φ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → S[X])
    (h : ∀ j k, Φ 0 j k = if j = k then 1 else 0) (j k : Fin (N + 1)) :
    tw d 0 Φ 0 j k = if j = k then 1 else 0 := by
  by_cases eq : j = k
  · subst k
    simp only [tw, h, hd0, zero_add, Nat.sub_self, ite_true, reflect_one, pow_zero]
  · simp only [tw, h, ite_eq_right eq, reflect_zero]

theorem tw_zero_row (D : ℕ) (Φ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → S[X])
    (h : ∀ j k, Φ 0 j k = 0) (j k : Fin (N + 1)) : tw d D Φ 0 j k = 0 := by
  exact (congrArg (reflect (D + d 0 + d j - d k)) (h j k)).trans reflect_zero

end Twist

section HV

variable {S : Type*} [CommRing S] {N : ℕ} (d : Fin (N + 1) → ℕ)
  (hd0 : d 0 = 0) (hd : ∀ i, i ≠ 0 → d i = 1 ∨ d i = 2)

theorem H_of_table (Φ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → S[X])
    (h1 : ∀ j k, Φ 0 j k = if j = k then 1 else 0) (hc : ∀ i j k, Φ i j k = Φ j i k)
    (hdg : ∀ i j k, i ≠ 0 → j ≠ 0 → (Φ i j k).natDegree ≤ d i + d j - d k) (i j k : Fin (N + 1)) :
    (Φ i j k).natDegree ≤ 0 + d i + d j - d k := by
  have row (x) : (Φ 0 x k).natDegree = 0 := by
    rw [h1]
    split <;> first | exact natDegree_one | exact natDegree_zero
  rcases eq_or_ne i 0 with rfl | hi
  · exact (row j).le.trans (Nat.zero_le _)
  rcases eq_or_ne j 0 with rfl | hj
  · rw [hc, row]
    exact Nat.zero_le _
  simpa only [zero_add] using hdg i j k hi hj

include hd0 hd in
private theorem vanishing (Φ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → S[X])
    (off : ∀ j k, j ≠ k → Φ 0 j k = 0) (comm : ∀ i j k, Φ i j k = Φ j i k)
    (i j k : Fin (N + 1)) (small : d i + d j < d k) : Φ i j k = 0 := by
  rcases eq_or_ne i 0 with rfl | hi
  · exact off j k (by rintro rfl; omega)
  rcases eq_or_ne j 0 with rfl | hj
  · exact (comm i 0 k).trans (off i k (by rintro rfl; omega))
  exact (small.not_ge ((d_le_two d hd0 hd k).trans
    (Nat.add_le_add (one_le_d d hd i hi) (one_le_d d hd j hj)))).elim

include hd0 hd in
theorem V_of_table (Φ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → S[X])
    (h1 : ∀ j k, Φ 0 j k = if j = k then 1 else 0) (hc : ∀ i j k, Φ i j k = Φ j i k)
    (i j k : Fin (N + 1)) (hlt : d i + d j < d k) : Φ i j k = 0 := by
  exact vanishing d hd0 hd Φ (fun a b ne => (h1 a b).trans (ite_eq_right ne)) hc i j k hlt

include hd0 hd in
theorem V_of_cochain (Φ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → S[X])
    (h1 : ∀ j k, Φ 0 j k = 0) (hc : ∀ i j k, Φ i j k = Φ j i k)
    (i j k : Fin (N + 1)) (hlt : d i + d j < d k) : Φ i j k = 0 := by
  exact vanishing d hd0 hd Φ (fun a b _ => h1 a b) hc i j k hlt

include hd0 hd in
private def reverseTable (T : TableAlgebra.Table S[X] N)
    (bound : ∀ i j k, i ≠ 0 → j ≠ 0 → (T.γ i j k).natDegree ≤ d i + d j - d k) :
    TableAlgebra.Table S[X] N where
  γ := tw d 0 T.γ
  unit := tw_unit d hd0 0 T.γ T.unit
  comm := tw_comm d 0 T.γ T.comm
  assoc i j l m := by
    apply sub_eq_zero.mp
    change _root_.InfCobSol.assoc (tw d 0 T.γ) i j l m = 0
    rw [← reflect_assoc d T.γ (H_of_table d T.γ T.unit T.comm bound)
      (V_of_table d hd0 hd T.γ T.unit T.comm) T.comm]
    have h : _root_.InfCobSol.assoc T.γ i j l m = 0 := sub_eq_zero.mpr (T.assoc i j l m)
    rw [h, reflect_zero]

end HV

section Characters

variable {K : Type u} [Field K] {n : ℕ} (T : TableAlgebra.Table K[X] n)

private def residue (z : TableAlgebra.TAlg T) (i : Fin (n + 1)) : K := constantCoeff (z.coord i)

/-- A row of the splitting matrix evaluated directly on the polynomial algebra. -/
private def character (v : Fin (n + 1) → K) (unit : v 0 = 1)
    (mult : ∀ i j, i ≠ 0 → j ≠ 0 → v i * v j = ∑ k, constantCoeff (T.γ i j k) * v k) :
    TableAlgebra.TAlg T →+* K where
  toFun x := ∑ i, v i * residue T x i
  map_zero' := by
    simp only [residue, TAlg.coord_zero, Pi.zero_apply, map_zero, mul_zero, Finset.sum_const_zero]
  map_one' := by
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0)]
    · rw [unit, one_mul, residue, TAlg.coord_one, Pi.single_eq_same, map_one]
    · intro i _ hi
      rw [residue, TAlg.coord_one, Pi.single_eq_of_ne hi, map_zero, mul_zero]
  map_add' x y := by
    simp only [residue, TAlg.coord_add, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
  map_mul' x y := by
    have row (j) : v 0 * v j = ∑ k, constantCoeff (T.γ 0 j k) * v k := by
      rw [unit, one_mul, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · rw [T.unit, ite_eq_left rfl, map_one, one_mul]
      · intro k _ hk
        rw [T.unit, ite_eq_right hk.symm, map_zero, zero_mul]
    have prod (i j) : v i * v j = ∑ k, constantCoeff (T.γ i j k) * v k := by
      rcases eq_or_ne i 0 with rfl | hi
      · exact row j
      rcases eq_or_ne j 0 with rfl | hj
      · simp only [T.comm i 0, mul_comm (v i) (v 0)]
        exact row i
      exact mult i j hi hj
    unfold residue
    rw [TAlg.coord_mul, Finset.sum_mul_sum]
    simp only [cst_apply, map_sum, map_mul, Finset.mul_sum]
    rw [sum3_rot]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_mul_mul_comm (v i) _ (v j), prod, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring

private theorem generated [IsAlgClosed K]
    (τ : Fin (n + 1) → Fin (n + 1) → K) (det : IsUnit (Matrix.det (Matrix.of τ)))
    (unit : ∀ j, τ j 0 = 1)
    (mult : ∀ j i l, i ≠ 0 → l ≠ 0 → τ j i * τ j l = ∑ k, constantCoeff (T.γ i l k) * τ j k) :
    ∃ y : TableAlgebra.TAlg T, ∀ z : TableAlgebra.TAlg T, ∃ f : Polynomial K[X],
      z - aeval y f ∈ (Ideal.span {(X : K[X])}) •
        (⊤ : Submodule K[X] (TableAlgebra.TAlg T)) := by
  classical
  let M := Matrix.of τ
  have invertible : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr det
  let χ j := character T (τ j) (unit j) (mult j)
  have value (x : TableAlgebra.TAlg T) (j) : χ j x = M.mulVec (residue T x) j := rfl
  let α : Fin (n + 1) ↪ K := Fin.valEmbedding.trans (Infinite.natEmbedding K)
  obtain ⟨w, hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr invertible α
  let y : TableAlgebra.TAlg T := ⟨fun i => C (w i)⟩
  have hy (j) : χ j y = α j := by
    have wy : residue T y = w := by
      funext i
      change (C (w i)).coeff 0 = w i
      rw [coeff_C_zero]
    rw [value, wy, hw]
  have scalar (j) :
      (χ j).comp ((algebraMap K[X] (TableAlgebra.TAlg T)).comp C) = RingHom.id K := by
    refine RingHom.ext fun c => ?_
    change (∑ i, τ j i *
      constantCoeff ((algebraMap K[X] (TableAlgebra.TAlg T) (C c)).coord i)) = c
    have coeff (b : K) : constantCoeff (C b) = b := by rw [constantCoeff_apply, coeff_C_zero]
    simp only [TAlg.algebraMap_coord, Pi.single_apply, apply_ite, coeff, map_zero,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, unit, one_mul]
  refine ⟨y, fun z => ?_⟩
  let f := Lagrange.interpolate Finset.univ α (fun j => χ j z)
  let x := z - aeval y (f.map C)
  have zero : residue T x = 0 := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr invertible
    rw [Matrix.mulVec_zero]
    funext j
    rw [← value]
    change χ j (z - aeval y (f.map C)) = 0
    rw [map_sub, aeval_def, eval₂_map, hom_eval₂, scalar, hy, sub_eq_zero]
    exact (Lagrange.eval_interpolate_at_node (fun a => χ a z) α.injective.injOn
      (Finset.mem_univ j)).symm
  refine ⟨f.map C, ?_⟩
  change x ∈ _
  rw [TAlg.eq_sum_coord_smul_basis T x]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul ?_ Submodule.mem_top
  exact Ideal.mem_span_singleton.mpr (X_dvd_iff.mpr (congrFun zero i))

end Characters

section Reverse

variable {K : Type*} [Field K] {n : ℕ}

private theorem window (f : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X])
    (s : K[X]) (hs : s ∉ Ideal.span {(X : K[X])}) :
    ∃ r : ℕ, s.natDegree ≤ r ∧ reflect r s ≠ 0 ∧ (reflect r s).natDegree = r ∧
      ∀ i j k, (f i j k).natDegree ≤ r := by
  let size (t : Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) := (f t.1 t.2.1 t.2.2).natDegree
  obtain ⟨m, hm⟩ := (Set.finite_range size).bddAbove
  let r := max s.natDegree m
  have h : s.natDegree ≤ r := le_max_left _ _
  have top : (reflect r s).coeff r ≠ 0 := by
    rw [coeff_reflect, revAt_le le_rfl, Nat.sub_self]
    exact fun hz => hs (Ideal.mem_span_singleton.mpr (X_dvd_iff.mpr hz))
  exact ⟨r, h, fun z => top (by rw [z, coeff_zero]),
    le_antisymm (natDegree_reflect_le.trans (max_le le_rfl h)) (le_natDegree_of_ne_zero top),
    fun i j k => (hm (Set.mem_range_self (f := size) (i,j,k))).trans (le_max_right _ _)⟩

private theorem reverseProduct (s a : K[X]) (r e : ℕ) (hs : s.natDegree ≤ r)
    (ha : a.natDegree ≤ e) : reflect (r + e) (s * reflect e a) = reflect r s * a := by
  rw [reflect_mul s _ hs (natDegree_reflect_le.trans (max_le le_rfl ha)),
    Polynomial.reflect_reflect]

end Reverse

section Main

open _root_.InfCobSol

variable {K : Type u} [Field K] [IsAlgClosed K] {n : ℕ} {B : Type v} [CommRing B] [Algebra K[X] B]
theorem main
    (b : Module.Basis (Fin (n + 1)) K[X] B) (d : Fin (n + 1) → ℕ)
    (hb0 : b 0 = 1) (hd0 : d 0 = 0) (hd : ∀ i, i ≠ 0 → d i = 1 ∨ d i = 2)
    (hdeg : ∀ i j k, i ≠ 0 → j ≠ 0 → ((b.repr (b i * b j)) k).natDegree ≤ d i + d j - d k)
    (τ : Fin (n + 1) → Fin (n + 1) → K) (hτu : IsUnit (Matrix.det (Matrix.of τ)))
    (hτ0 : ∀ j, τ j 0 = 1)
    (hτm : ∀ j i i', i ≠ 0 → i' ≠ 0 →
      τ j i * τ j i' = ∑ k, ((b.repr (b i * b i')) k).coeff (d i + d i' - d k) * τ j k)
    (A' : Type w) [CommRing A'] (A : Type w') [CommRing A]
    (π : A' →+* A) (hπ : Function.Surjective π) (ε : A') (hker : ∀ a : A', π a = 0 ↔ ε ∣ a)
    (ρ : A →+* K) (hρ : Function.Surjective ρ)
    (hann : ∀ a : A', ε * a = 0 → ρ (π a) = 0)
    (γ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → A[X])
    (hγ1 : ∀ j k, γ 0 j k = if j = k then 1 else 0)
    (hγc : ∀ i j k, γ i j k = γ j i k)
    (hγa : ∀ i j l m, ∑ k, γ i j k * γ k l m = ∑ k, γ j l k * γ i k m)
    (hγd : ∀ i j k, i ≠ 0 → j ≠ 0 → (γ i j k).natDegree ≤ d i + d j - d k)
    (hγB : ∀ i j k, (γ i j k).map ρ = b.repr (b i * b j) k)
    (γ' : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → A'[X])
    (hγ'1 : ∀ j k, γ' 0 j k = if j = k then 1 else 0)
    (hγ'c : ∀ i j k, γ' i j k = γ' j i k)
    (hγ'π : ∀ i j k, (γ' i j k).map π = γ i j k)
    (hγ'd : ∀ i j k, i ≠ 0 → j ≠ 0 → (γ' i j k).natDegree ≤ d i + d j - d k)
    (ac : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → A'[X])
    (hac : ∀ i j l m, (∑ k, γ' i j k * γ' k l m) - (∑ k, γ' j l k * γ' i k m) =
      Polynomial.C ε * ac i j l m)
    (hacd : ∀ i j l m, (ac i j l m).natDegree ≤ d i + d j + d l - d m) :
    ∃ t : K[X], t ≠ 0 ∧ ∃ φ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X],
      (∀ j k, φ 0 j k = 0) ∧ (∀ i j k, φ i j k = φ j i k) ∧
      (∀ i j k, i ≠ 0 → j ≠ 0 → (φ i j k).natDegree ≤ t.natDegree + d i + d j - d k) ∧
      ∀ i j l m, D2 (fun i j k => b.repr (b i * b j) k) φ i j l m =
        t * (ac i j l m).map (ρ.comp π) := by
  classical
  let T : TableAlgebra.Table K[X] n := tableOfBasis b hb0
  let U := reverseTable d hd0 hd T hdeg
  let V := reverseTable d hd0 hd (⟨γ, hγ1, hγc, hγa⟩ : TableAlgebra.Table A[X] n) hγd
  have product (j i l) (hi : i ≠ 0) (hl : l ≠ 0) :
      τ j i * τ j l = ∑ k, constantCoeff (U.γ i l k) * τ j k := by
    rw [hτm j i l hi hl]
    refine Finset.sum_congr rfl fun k _ => congrArg (· * τ j k) ?_
    change _ = (reflect (0 + d i + d l - d k) (b.repr (b i * b l) k)).coeff 0
    rw [coeff_reflect, revAt_zero, zero_add]
  let c := TAlg.basis U
  have specializes (i j k) : (V.γ i j k).map ρ = c.repr (c i * c j) k := by
    rw [show c = TAlg.basis U from rfl, TAlg.repr_basis_mul_basis]
    change (reflect (0 + d i + d j - d k) (γ i j k)).map ρ =
      reflect (0 + d i + d j - d k) (b.repr (b i * b j) k)
    rw [← reflect_map, hγB]
  let g := tw d 0 γ'
  have lifts (i j k) : (g i j k).map π = V.γ i j k := by
    change (reflect (0 + d i + d j - d k) (γ' i j k)).map π =
      reflect (0 + d i + d j - d k) (γ i j k)
    rw [← reflect_map, hγ'π]
  let a i j l m := reflect (d i + d j + d l - d m) (ac i j l m)
  have defect (i j l m) : assoc g i j l m = C ε * a i j l m := by
    have source : assoc γ' i j l m = C ε * ac i j l m := hac i j l m
    exact (reflect_assoc d γ' (H_of_table d γ' hγ'1 hγ'c hγ'd)
      (V_of_table d hd0 hd γ' hγ'1 hγ'c) hγ'c i j l m).symm.trans
      ((congrArg (reflect _) source).trans (reflect_C_mul _ _ _))
  obtain ⟨s, hs, f, unit, comm, localEq⟩ := LocCobSol.main c (TAlg.basis_zero U)
    A' A π hπ ε hker ρ hρ hann V.γ V.unit V.comm V.assoc specializes
    g (tw_unit d hd0 0 γ' hγ'1) (tw_comm d 0 γ' hγ'c) lifts a defect (Ideal.span {X})
    (PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X)
    (generated U τ hτu hτ0 product)
  obtain ⟨r, hr, nonzero, degree, bound⟩ := window f s hs
  have vanish := V_of_cochain d hd0 hd f unit comm
  have weight (i j k) : (f i j k).natDegree ≤ r + d i + d j - d k := by
    rcases lt_or_ge (d i + d j) (d k) with lt | ge
    · rw [vanish i j k lt, natDegree_zero]
      exact Nat.zero_le _
    · exact (bound i j k).trans (by omega)
  refine ⟨reflect r s, nonzero, tw d r f, tw_zero_row d r f unit, tw_comm d r f comm,
    fun i j k _ _ => ?_, fun i j l m => ?_⟩
  · rw [degree]
    exact natDegree_tw_le d r f weight i j k
  · have equation : D2 U.γ f i j l m = s * (a i j l m).map (ρ.comp π) := by
      unfold D2 Exists_mul_eq_hochschild_coboundary_of_discr_ne_zero.GenH2Sol.D2 pairSum
      simpa only [c, TAlg.repr_basis_mul_basis] using localEq i j l m
    have recover : tw d 0 U.γ = T.γ := funext fun x => funext fun y => funext (tw_tw d T.γ x y)
    have upper := natDegree_tw_le d 0 T.γ (H_of_table d T.γ T.unit T.comm hdeg)
    change D2 T.γ (tw d r f) i j l m = _
    rw [← recover, ← reflect_D2 d r U.γ f upper (V_of_table d hd0 hd U.γ U.unit U.comm)
      U.comm weight vanish comm, equation]
    unfold a
    rw [← reflect_map]
    exact reverseProduct _ _ _ _ hr (natDegree_map_le.trans (hacd i j l m))

end Main

end InfCobSol

end

theorem _root_.AlgebraicCurve.exists_coboundary_at_infinity_of_smallExtension_of_split
    (K : Type u) [Field K] [IsAlgClosed K] (n : ℕ) (B : Type v) [CommRing B] [Algebra K[X] B]
    (b : Module.Basis (Fin (n + 1)) K[X] B) (d : Fin (n + 1) → ℕ)
    (hb0 : b 0 = 1) (hd0 : d 0 = 0) (hd : ∀ i, i ≠ 0 → d i = 1 ∨ d i = 2)
    (hdeg : ∀ i j k, i ≠ 0 → j ≠ 0 → ((b.repr (b i * b j)) k).natDegree ≤ d i + d j - d k)
    (hinf : ∃ τ : Fin (n + 1) → Fin (n + 1) → K,
      IsUnit (Matrix.det (Matrix.of τ)) ∧
      (∀ j, τ j 0 = 1) ∧
      ∀ j i i', i ≠ 0 → i' ≠ 0 →
        τ j i * τ j i' = ∑ k, ((b.repr (b i * b i')) k).coeff (d i + d i' - d k) * τ j k)
    (A' : Type w) [CommRing A'] (A : Type w') [CommRing A]
    (π : A' →+* A) (hπ : Function.Surjective π) (ε : A') (hker : ∀ a : A', π a = 0 ↔ ε ∣ a)
    (ρ : A →+* K) (hρ : Function.Surjective ρ)
    (hann : ∀ a : A', ε * a = 0 → ρ (π a) = 0)
    (γ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → A[X])
    (hγ1 : ∀ j k, γ 0 j k = if j = k then 1 else 0)
    (hγc : ∀ i j k, γ i j k = γ j i k)
    (hγa : ∀ i j l m, ∑ k, γ i j k * γ k l m = ∑ k, γ j l k * γ i k m)
    (hγd : ∀ i j k, i ≠ 0 → j ≠ 0 → (γ i j k).natDegree ≤ d i + d j - d k)
    (hγB : ∀ i j k, (γ i j k).map ρ = b.repr (b i * b j) k)
    (γ' : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → A'[X])
    (hγ'1 : ∀ j k, γ' 0 j k = if j = k then 1 else 0)
    (hγ'c : ∀ i j k, γ' i j k = γ' j i k)
    (hγ'π : ∀ i j k, (γ' i j k).map π = γ i j k)
    (hγ'd : ∀ i j k, i ≠ 0 → j ≠ 0 → (γ' i j k).natDegree ≤ d i + d j - d k)
    (ac : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → A'[X])
    (hac : ∀ i j l m, (∑ k, γ' i j k * γ' k l m) - (∑ k, γ' j l k * γ' i k m) =
      Polynomial.C ε * ac i j l m)
    (hacd : ∀ i j l m, (ac i j l m).natDegree ≤ d i + d j + d l - d m) :
    ∃ t : K[X], t ≠ 0 ∧ ∃ φ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X],
      (∀ j k, φ 0 j k = 0) ∧ (∀ i j k, φ i j k = φ j i k) ∧
      (∀ i j k, i ≠ 0 → j ≠ 0 → (φ i j k).natDegree ≤ t.natDegree + d i + d j - d k) ∧
      ∀ i j l m, (∑ k, φ j l k * b.repr (b i * b k) m) - (∑ k, b.repr (b i * b j) k * φ k l m) +
          (∑ k, b.repr (b j * b l) k * φ i k m) - (∑ k, φ i j k * b.repr (b k * b l) m) =
        t * (ac i j l m).map (ρ.comp π) := by
  obtain ⟨τ, hτu, hτ0, hτm⟩ := hinf
  exact InfCobSol.main b d hb0 hd0 hd hdeg τ hτu hτ0 hτm A' A π hπ ε hker ρ hρ hann γ hγ1 hγc hγa
    hγd
    hγB γ' hγ'1 hγ'c hγ'π hγ'd ac hac hacd
end AlgebraicCurves.Geometry.Proofs.Exists_coboundary_at_infinity_of_smallExtension_of_split
end ProofImplementation
