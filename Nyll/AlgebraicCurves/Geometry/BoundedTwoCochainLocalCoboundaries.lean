/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.TableAlgebra
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Algebra.Notation.Pi.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.EuclideanDomain.Defs
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.LinearCombination
public import Nyll.AlgebraicCurves.Geometry.MulEqHochschildCoboundary

/-!
# Patching bounded two-cochains

The multipliers form the inverse image of the submodule of normalized
symmetric boundaries. Local solvability yields an unrestricted solution.
Compare it with the solution at infinity and add the boundary of the
polynomial quotient, leaving just a bounded remainder.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Geometry.Proofs.Exists_bounded_two_cochain_of_local_coboundaries

open Polynomial

universe u

noncomputable section

namespace PatchSol

section TableAlgebra

open _root_.TableAlgebra
open scoped _root_.TableAlgebra.TAlg

variable {R : Type*} [CommRing R] {N : ℕ}

export AlgebraicCurves.Geometry.Proofs.Exists_mul_eq_hochschild_coboundary_of_discr_ne_zero.GenH2Sol
  (pairSum D1 D2 D1_smul hd2_expand)

section Semantics

variable (T : Table R N)

/-- Apply the transposed matrix to a column vector. -/
def L1 (lam : Fin (N + 1) → Fin (N + 1) → R) (x : TAlg T) : TAlg T :=
  ⟨fun m => pairSum x.coord (fun i => lam i m)⟩

/-- The two-cochain acts by the shared bilinear contraction. -/
def L2 (φ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R) (x y : TAlg T) : TAlg T :=
  ⟨cst φ x.coord y.coord⟩

/-- The differential on endomorphisms. -/
def hd1 (lam : Fin (N + 1) → Fin (N + 1) → R) (x y : TAlg T) : TAlg T :=
  let f := L1 T lam
  x * f y - f (x * y) + f x * y

/-- Alternating sum of the four coface operations. -/
def hd2 (Φ : TAlg T → TAlg T → TAlg T) (x y z : TAlg T) : TAlg T :=
  let outer := x * Φ y z - Φ (x * y) z
  outer + Φ x (y * z) - Φ x y * z

-- A matrix acts as a two-cochain with its first input set to the unit.
private theorem asTwo (lam : Fin (N + 1) → Fin (N + 1) → R) (x : TAlg T) :
    (L1 T lam x).coord = cst (fun _ => lam) (Pi.single 0 1) x.coord := by
  funext m
  exact (TableAlgebra.cst_single_left (fun _ => lam) 0 x.coord m).symm

theorem coord_mul_L1 (lam : Fin (N + 1) → Fin (N + 1) → R) (x y : TAlg T) (m : Fin (N + 1)) :
    (_root_.TableAlgebra.TAlg.coord (x * L1 T lam y)) m =
      ∑ i, ∑ j, (_root_.TableAlgebra.TAlg.coord x) i * (_root_.TableAlgebra.TAlg.coord y) j *
        ∑ q, lam j q * (_root_.TableAlgebra.Table.γ T) i q m := by
  rw [TAlg.coord_mul, asTwo, cst_cst_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single 0]
  · simp only [Pi.single_eq_same, mul_one]
  · intro l nz
    simp only [Pi.single_eq_of_ne nz, mul_zero, zero_mul, Finset.sum_const_zero]

theorem coord_L1_mul (lam : Fin (N + 1) → Fin (N + 1) → R) (x y : TAlg T) (m : Fin (N + 1)) :
    (_root_.TableAlgebra.TAlg.coord (L1 T lam (x * y))) m =
      ∑ i, ∑ j, (_root_.TableAlgebra.TAlg.coord x) i * (_root_.TableAlgebra.TAlg.coord y) j *
        ∑ q, (_root_.TableAlgebra.Table.γ T) i j q * lam q m := by
  rw [asTwo, TAlg.coord_mul, cst_cst_right, Fintype.sum_eq_single 0]
  · simp only [Pi.single_eq_same, one_mul]
  · intro l nz
    simp only [Pi.single_eq_of_ne nz, zero_mul, Finset.sum_const_zero]

theorem sum3_rot' (f : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R) :
    ∑ q, ∑ j, ∑ i, f q j i = ∑ i, ∑ j, ∑ q, f q j i := by
  exact (sum3_rot f).trans Finset.sum_comm

theorem coord_L1_mul' (lam : Fin (N + 1) → Fin (N + 1) → R) (x y : TAlg T) (m : Fin (N + 1)) :
    (_root_.TableAlgebra.TAlg.coord (L1 T lam x * y)) m =
      ∑ i, ∑ j, (_root_.TableAlgebra.TAlg.coord x) i * (_root_.TableAlgebra.TAlg.coord y) j *
        ∑ q, lam i q * (_root_.TableAlgebra.Table.γ T) q j m := by
  rw [TAlg.coord_mul, asTwo, cst_cst_left, Fintype.sum_eq_single 0]
  · simp only [Pi.single_eq_same, one_mul]
  · intro l nz
    simp only [Pi.single_eq_of_ne nz, zero_mul, Finset.sum_const_zero]

theorem coord_hd1 (lam : Fin (N + 1) → Fin (N + 1) → R) (x y : TAlg T) (m : Fin (N + 1)) :
    (_root_.TableAlgebra.TAlg.coord (hd1 T lam x y)) m =
      ∑ i, ∑ j, (_root_.TableAlgebra.TAlg.coord x) i * (_root_.TableAlgebra.TAlg.coord y) j *
        D1 (_root_.TableAlgebra.Table.γ T) lam i j m := by
  change (x * L1 T lam y).coord m - (L1 T lam (x * y)).coord m +
    (L1 T lam x * y).coord m = _
  rw [coord_mul_L1, coord_L1_mul, coord_L1_mul']
  simp only [D1, pairSum, mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem coord_hd2 (φ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R) (x y z : TAlg T)
    (s : Fin (N + 1)) :
    (_root_.TableAlgebra.TAlg.coord (hd2 T (L2 T φ) x y z)) s =
      ∑ k, ∑ l, ∑ t, (_root_.TableAlgebra.TAlg.coord x) k * (_root_.TableAlgebra.TAlg.coord y) l *
        (_root_.TableAlgebra.TAlg.coord z) t * D2 (_root_.TableAlgebra.Table.γ T) φ k l t s := by
  exact hd2_expand T.γ φ x.coord y.coord z.coord s

theorem sum2_single (f : Fin (N + 1) → Fin (N + 1) → R) (i j : Fin (N + 1)) :
    ∑ k, ∑ q, (Pi.single i 1 : Fin (N + 1) → R) k * (Pi.single j 1 : Fin (N + 1) → R) q * f k q =
      f i j := by
  exact congrFun (TableAlgebra.cst_single_single (fun k q _ => f k q) i j) 0

theorem sum3_single (f : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R) (i j l : Fin (N + 1)) :
    ∑ k, ∑ q, ∑ t, (Pi.single i 1 : Fin (N + 1) → R) k * (Pi.single j 1 : Fin (N + 1) → R) q *
      (Pi.single l 1 : Fin (N + 1) → R) t * f k q t = f i j l := by
  have atLast (k q : Fin (N + 1)) :
      ∑ t, (Pi.single i 1 : Fin (N + 1) → R) k * (Pi.single j 1 : Fin (N + 1) → R) q *
        (Pi.single l 1 : Fin (N + 1) → R) t * f k q t =
        (Pi.single i 1 : Fin (N + 1) → R) k * (Pi.single j 1 : Fin (N + 1) → R) q * f k q l := by
    rw [Fintype.sum_eq_single l]
    · rw [Pi.single_eq_same, mul_one]
    · exact fun t ne => by rw [Pi.single_eq_of_ne ne, mul_zero, zero_mul]
  simp_rw [atLast]
  exact sum2_single (fun k q => f k q l) i j

theorem L2_D1_eq_hd1 (lam : Fin (N + 1) → Fin (N + 1) → R) (y z : TAlg T) :
    L2 T (D1 (_root_.TableAlgebra.Table.γ T) lam) y z = hd1 T lam y z := by
  exact TAlg.ext T (funext fun m => (coord_hd1 T lam y z m).symm)

theorem hd2_hd1_eq_zero (lam : Fin (N + 1) → Fin (N + 1) → R) (x y z : TAlg T) :
    hd2 T (hd1 T lam) x y z = 0 := by
  simp only [hd2, hd1, mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
  abel

theorem D2_D1 (lam : Fin (N + 1) → Fin (N + 1) → R) (i j l m : Fin (N + 1)) :
    D2 (_root_.TableAlgebra.Table.γ T) (D1 (_root_.TableAlgebra.Table.γ T) lam) i j l m = 0 := by
  have agree : L2 T (D1 T.γ lam) = hd1 T lam :=
    funext fun x => funext (L2_D1_eq_hd1 T lam x)
  have test := coord_hd2 T (D1 T.γ lam) (TAlg.e T i) (TAlg.e T j) (TAlg.e T l) m
  simpa only [agree, hd2_hd1_eq_zero, TAlg.coord_zero, Pi.zero_apply, TAlg.coord_e,
    sum3_single] using test.symm

end Semantics

section Linear

variable (γ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R)

private def second (i j l m : Fin (N + 1)) :
    (Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R) →ₗ[R] R where
  toFun φ := D2 γ φ i j l m
  map_add' φ ψ := by
    simp only [D2, pairSum, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
    abel
  map_smul' c φ := by
    simp only [D2, pairSum, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      mul_add, Finset.mul_sum, mul_assoc, mul_left_comm]

theorem D2_add (φ φ' : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R) (i j l m : Fin (N + 1)) :
    D2 γ (φ + φ') i j l m = D2 γ φ i j l m + D2 γ φ' i j l m := by
  exact map_add (second γ i j l m) φ φ'

theorem D2_smul (c : R) (φ : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R) (i j l m : Fin (N + 1)) :
    D2 γ (c • φ) i j l m = c * D2 γ φ i j l m := by
  exact map_smul (second γ i j l m) c φ

theorem D2_zero (i j l m : Fin (N + 1)) :
    D2 γ (0 : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R) i j l m = 0 := by
  exact map_zero (second γ i j l m)

theorem D2_sub (φ φ' : Fin (N + 1) → Fin (N + 1) → Fin (N + 1) → R) (i j l m : Fin (N + 1)) :
    D2 γ (φ - φ') i j l m = D2 γ φ i j l m - D2 γ φ' i j l m := by
  exact map_sub (second γ i j l m) φ φ'

theorem D1_add (lam lam' : Fin (N + 1) → Fin (N + 1) → R) (i j m : Fin (N + 1)) :
    D1 γ (lam + lam') i j m = D1 γ lam i j m + D1 γ lam' i j m := by
  simp only [D1, pairSum, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  abel

theorem D1_symm (hγc : ∀ i j k, γ i j k = γ j i k) (lam : Fin (N + 1) → Fin (N + 1) → R)
    (i j m : Fin (N + 1)) : D1 γ lam i j m = D1 γ lam j i m := by
  simp only [D1, pairSum, hγc]
  abel

theorem D1_norm (hγ1 : ∀ j k, γ 0 j k = if j = k then 1 else 0)
    (lam : Fin (N + 1) → Fin (N + 1) → R) (hlam : ∀ m, lam 0 m = 0) (j m : Fin (N + 1)) :
    D1 γ lam 0 j m = 0 := by
  simp only [D1, pairSum, hlam, hγ1, mul_ite, ite_mul, mul_zero, zero_mul, one_mul,
    mul_one, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, sub_self, add_zero]

end Linear

end TableAlgebra

section Degrees

variable {K : Type u} [Field K] {n : ℕ} (d : Fin (n + 1) → ℕ)
  (hd0 : d 0 = 0) (hd : ∀ i, i ≠ 0 → d i = 1 ∨ d i = 2)
  (γ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X])
  (hγ1 : ∀ j k, γ 0 j k = if j = k then 1 else 0)
  (hγc : ∀ i j k, γ i j k = γ j i k)
  (hγd : ∀ i j k, i ≠ 0 → j ≠ 0 → (γ i j k).natDegree ≤ d i + d j - d k)

include hd0 hd in
theorem d_le_two (m : Fin (n + 1)) : d m ≤ 2 := by
  exact (eq_or_ne m 0).elim (fun eq => by rw [eq, hd0]; exact Nat.zero_le _)
    (fun ne => (hd m ne).elim (fun h => h.le.trans (by decide)) Eq.le)
include hd in
theorem one_le_d (m : Fin (n + 1)) (hm : m ≠ 0) : 1 ≤ d m := by
  exact (hd m hm).elim (fun h => h.ge) (fun h => by rw [h]; decide)
include hγ1 hγc in
theorem natDegree_γ_zero_right (i m : Fin (n + 1)) : (γ i 0 m).natDegree = 0 := by
  rw [hγc i, hγ1]
  split <;> first | exact natDegree_zero | exact natDegree_one
include hd0 hd hγ1 hγc hγd in
theorem natDegree_D1_le (E : ℕ) (r : Fin (n + 1) → Fin (n + 1) → K[X]) (hr0 : ∀ m, r 0 m = 0)
    (hr : ∀ i m, r i m = 0 ∨ (r i m).natDegree + 1 ≤ E) (i j m : Fin (n + 1)) (hi : i ≠ 0)
    (hj : j ≠ 0) : (D1 γ r i j m).natDegree ≤ E + d i + d j - d m := by
  have upper := d_le_two d hd0 hd
  have lower := one_le_d d hd
  have size : d m ≤ d i + d j := by
    have := lower i hi
    have := lower j hj
    have := upper m
    omega
  have side (a b : Fin (n + 1)) (ha : a ≠ 0) (hb : b ≠ 0) :
      (pairSum (r b) (fun k => γ a k m)).natDegree ≤ E + d a + d b - d m := by
    unfold pairSum
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro k _
    dsimp only
    rcases hr b k with zero | small
    · rw [zero, zero_mul, natDegree_zero]; exact Nat.zero_le _
    refine natDegree_mul_le.trans ?_
    have := lower a ha
    have := lower b hb
    have := upper m
    rcases eq_or_ne k 0 with same | different
    · subst k
      rw [natDegree_γ_zero_right γ hγ1 hγc]
      omega
    · have := hγd a k m ha different
      have := upper k
      omega
  have middle : (pairSum (γ i j) (fun k => r k m)).natDegree ≤ E + d i + d j - d m := by
    unfold pairSum
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro k _
    dsimp only
    rcases eq_or_ne k 0 with rfl | nk
    · rw [hr0, mul_zero, natDegree_zero]; exact Nat.zero_le _
    rcases hr k m with zero | small
    · rw [zero, mul_zero, natDegree_zero]; exact Nat.zero_le _
    have := hγd i j k hi hj
    have := lower k nk
    have := upper m
    exact natDegree_mul_le.trans (by omega)
  rw [D1, show (fun k => γ k j m) = (fun k => γ j k m) from funext fun k => hγc k j m]
  refine (natDegree_add_le _ _).trans (max_le
    ((natDegree_sub_le _ _).trans (max_le (side i j hi hj) middle)) ?_)
  exact (side j i hj hi).trans (by omega)

end Degrees

section Main

variable {K : Type u} [Field K] {n : ℕ}

/-- Three-cochains represented by normalized symmetric two-cochains. -/
def boundaries (γ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X]) :
    Submodule K[X] (Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X]) where
  carrier := {c | ∃ φ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X],
    (∀ j k, φ 0 j k = 0) ∧ (∀ i j k, φ i j k = φ j i k) ∧
    ∀ i j l m, D2 γ φ i j l m = c i j l m}
  zero_mem' := ⟨0, fun _ _ => rfl, fun _ _ _ => rfl, D2_zero γ⟩
  add_mem' := by
    rintro _ _ ⟨f, f0, fs, df⟩ ⟨g, g0, gs, dg⟩
    exact ⟨f + g, fun j k => (congrArg₂ (· + ·) (f0 j k) (g0 j k)).trans (zero_add _),
      fun i j k => congrArg₂ (· + ·) (fs i j k) (gs i j k),
      fun i j l m => (D2_add γ f g i j l m).trans (congrArg₂ (· + ·) (df i j l m) (dg i j l m))⟩
  smul_mem' := by
    rintro u _ ⟨f, f0, fs, df⟩
    exact ⟨u • f, fun j k => (congrArg (u • ·) (f0 j k)).trans (smul_zero _),
      fun i j k => congrArg (u • ·) (fs i j k),
      fun i j l m => (D2_smul γ u f i j l m).trans (congrArg (u * ·) (df i j l m))⟩

/-- Pull the submodule of boundaries back along the line generated by a. -/
def multIdeal (γ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X])
    (a : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X]) : Ideal K[X] :=
  (boundaries γ).comap ((LinearMap.id : K[X] →ₗ[K[X]] K[X]).smulRight a)

theorem mem_multIdeal (γ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X])
    (a : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X]) (s : K[X]) :
    s ∈ multIdeal γ a ↔ ∃ φ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X],
      (∀ j k, φ 0 j k = 0) ∧ (∀ i j k, φ i j k = φ j i k) ∧
        ∀ i j l m, D2 γ φ i j l m = s * a i j l m :=
  Iff.rfl

private theorem cancelDegree {s p : K[X]} {b : ℕ} (hs : s ≠ 0)
    (bound : (s * p).natDegree ≤ s.natDegree + b) : p.natDegree ≤ b := by
  rcases eq_or_ne p 0 with rfl | ne
  · rw [natDegree_zero]; exact Nat.zero_le _
  rw [natDegree_mul hs ne] at bound
  exact Nat.le_of_add_le_add_left bound

theorem main (d : Fin (n + 1) → ℕ)
    (hd0 : d 0 = 0) (hd : ∀ i, i ≠ 0 → d i = 1 ∨ d i = 2)
    (γ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X])
    (hγ1 : ∀ j k, γ 0 j k = if j = k then 1 else 0)
    (hγc : ∀ i j k, γ i j k = γ j i k)
    (hγa : ∀ i j l m, ∑ k, γ i j k * γ k l m = ∑ k, γ j l k * γ i k m)
    (hγd : ∀ i j k, i ≠ 0 → j ≠ 0 → (γ i j k).natDegree ≤ d i + d j - d k)
    (a : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X])
    (hloc : ∀ P : Ideal K[X], P.IsMaximal → ∃ s : K[X], s ∉ P ∧ s ∈ multIdeal γ a)
    (t : K[X]) (ht : t ≠ 0) (φi : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X])
    (hφi1 : ∀ j k, φi 0 j k = 0) (hφic : ∀ i j k, φi i j k = φi j i k)
    (hφid : ∀ i j k, i ≠ 0 → j ≠ 0 → (φi i j k).natDegree ≤ t.natDegree + d i + d j - d k)
    (hφia : ∀ i j l m, D2 γ φi i j l m = t * a i j l m)
    (hgen : ∀ ψ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X],
      (∀ j k, ψ 0 j k = 0) → (∀ i j k, ψ i j k = ψ j i k) → (∀ i j l m, D2 γ ψ i j l m = 0) →
      ∃ u : K[X], u ≠ 0 ∧ ∃ lam : Fin (n + 1) → Fin (n + 1) → K[X], (∀ m, lam 0 m = 0) ∧
        ∀ i j m, u * ψ i j m = D1 γ lam i j m) :
    ∃ φ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X],
      (∀ j k, φ 0 j k = 0) ∧ (∀ i j k, φ i j k = φ j i k) ∧
      (∀ i j k, i ≠ 0 → j ≠ 0 → (φ i j k).natDegree ≤ d i + d j - d k) ∧
      ∀ i j l m, D2 γ φ i j l m = a i j l m := by
  have unitMem : (1 : K[X]) ∈ multIdeal γ a := by
    by_contra missing
    obtain ⟨P, maxP, containment⟩ := Ideal.exists_le_maximal (multIdeal γ a)
      (fun eq => missing (eq.symm ▸ Submodule.mem_top))
    obtain ⟨s, outside, inside⟩ := hloc P maxP
    exact outside (containment inside)
  obtain ⟨f, f0, fs, df⟩ := (mem_multIdeal γ a 1).mp unitMem
  simp only [one_mul] at df
  obtain ⟨u, nz, h, h0, dh⟩ := hgen (φi - t • f)
    (fun j k => by simp only [Pi.sub_apply, Pi.smul_apply, hφi1, f0, smul_zero, sub_zero])
    (fun i j k => by simp only [Pi.sub_apply, Pi.smul_apply, fs i j k, hφic i j k])
    (fun i j l m => by rw [D2_sub, hφia, D2_smul, df, sub_self])
  let s := u * t
  have snz : s ≠ 0 := mul_ne_zero nz ht
  let q i k := h i k / s
  let r i k := h i k % s
  have div : h = s • q + r :=
    funext fun i => funext fun k => (EuclideanDomain.div_add_mod (h i k) s).symm
  have rem (i k) : r i k = 0 ∨ (r i k).natDegree + 1 ≤ s.natDegree :=
    (eq_or_ne (r i k) 0).imp_right fun ne =>
      Polynomial.natDegree_lt_natDegree ne (EuclideanDomain.mod_lt (h i k) snz)
  have q0 (m) : q 0 m = 0 := by simp only [q, h0, EuclideanDomain.zero_div]
  have r0 (m) : r 0 m = 0 := by simp only [r, h0, EuclideanDomain.zero_mod]
  refine ⟨f + D1 γ q, fun j k => ?_, fun i j k => ?_, fun i j k hi hj => ?_, fun i j l m => ?_⟩
  · simp only [Pi.add_apply, f0, D1_norm γ hγ1 q q0, zero_add]
  · exact congrArg₂ (· + ·) (fs i j k) (D1_symm γ hγc q i j k)
  · apply cancelDegree snz
    have relation := dh i j k
    rw [div, D1_add, D1_smul] at relation
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at relation
    have scaled : s * (f + D1 γ q) i j k = u * φi i j k - D1 γ r i j k := by
      simp only [Pi.add_apply, s] at relation ⊢
      linear_combination -relation
    rw [scaled]
    refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ?_)
    · have := hφid i j k hi hj
      rw [show s.natDegree = u.natDegree + t.natDegree from natDegree_mul nz ht]
      omega
    · exact (natDegree_D1_le d hd0 hd γ hγ1 hγc hγd s.natDegree r r0 rem i j k hi hj).trans
        (by omega)
  · rw [D2_add, df, D2_D1 (⟨γ, hγ1, hγc, hγa⟩ : TableAlgebra.Table K[X] n), add_zero]

end Main

end PatchSol

end

open PatchSol in
theorem _root_.AlgebraicCurve.exists_bounded_two_cochain_of_local_coboundaries
    (K : Type u) [Field K] (n : ℕ) (d : Fin (n + 1) → ℕ)
    (hd0 : d 0 = 0) (hd : ∀ i, i ≠ 0 → d i = 1 ∨ d i = 2)
    (γ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X])
    (hγ1 : ∀ j k, γ 0 j k = if j = k then 1 else 0)
    (hγc : ∀ i j k, γ i j k = γ j i k)
    (hγa : ∀ i j l m, ∑ k, γ i j k * γ k l m = ∑ k, γ j l k * γ i k m)
    (hγd : ∀ i j k, i ≠ 0 → j ≠ 0 → (γ i j k).natDegree ≤ d i + d j - d k)
    (a : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X])
    (hloc : ∀ P : Ideal K[X], P.IsMaximal → ∃ s : K[X], s ∉ P ∧
      ∃ φ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X],
        (∀ j k, φ 0 j k = 0) ∧ (∀ i j k, φ i j k = φ j i k) ∧
        ∀ i j l m, (∑ k, φ j l k * γ i k m) - (∑ k, γ i j k * φ k l m) +
          (∑ k, γ j l k * φ i k m) - (∑ k, φ i j k * γ k l m) = s * a i j l m)
    (hinfty : ∃ t : K[X], t ≠ 0 ∧
      ∃ φ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X],
        (∀ j k, φ 0 j k = 0) ∧ (∀ i j k, φ i j k = φ j i k) ∧
        (∀ i j k, i ≠ 0 → j ≠ 0 → (φ i j k).natDegree ≤ t.natDegree + d i + d j - d k) ∧
        ∀ i j l m, (∑ k, φ j l k * γ i k m) - (∑ k, γ i j k * φ k l m) +
          (∑ k, γ j l k * φ i k m) - (∑ k, φ i j k * γ k l m) = t * a i j l m)
    (hgen : ∀ ψ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X],
      (∀ j k, ψ 0 j k = 0) → (∀ i j k, ψ i j k = ψ j i k) →
      (∀ i j l m, (∑ k, ψ j l k * γ i k m) - (∑ k, γ i j k * ψ k l m) +
          (∑ k, γ j l k * ψ i k m) - (∑ k, ψ i j k * γ k l m) = 0) →
      ∃ u : K[X], u ≠ 0 ∧ ∃ lam : Fin (n + 1) → Fin (n + 1) → K[X], (∀ m, lam 0 m = 0) ∧
        ∀ i j m, u * ψ i j m =
          (∑ k, lam j k * γ i k m) - (∑ k, γ i j k * lam k m) + (∑ k, lam i k * γ k j m)) :
    ∃ φ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X],
      (∀ j k, φ 0 j k = 0) ∧ (∀ i j k, φ i j k = φ j i k) ∧
      (∀ i j k, i ≠ 0 → j ≠ 0 → (φ i j k).natDegree ≤ d i + d j - d k) ∧
      ∀ i j l m, (∑ k, φ j l k * γ i k m) - (∑ k, γ i j k * φ k l m) +
        (∑ k, γ j l k * φ i k m) - (∑ k, φ i j k * γ k l m) = a i j l m := by
  obtain ⟨t, ht, g, g0, gs, gd, dg⟩ := hinfty
  refine main d hd0 hd γ hγ1 hγc hγa hγd a ?_ t ht g g0 gs gd dg hgen
  intro P maximal
  obtain ⟨s, hs, witness⟩ := hloc P maximal
  exact ⟨s, hs, (mem_multIdeal γ a s).mpr witness⟩
end AlgebraicCurves.Geometry.Proofs.Exists_bounded_two_cochain_of_local_coboundaries
end ProofImplementation
