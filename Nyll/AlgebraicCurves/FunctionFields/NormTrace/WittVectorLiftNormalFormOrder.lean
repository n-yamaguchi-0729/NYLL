/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.TableAlgebra
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.RingTheory.WittVector.Truncated
public import Nyll.AlgebraicCurves.FunctionFields.Constants.LiftNormalFormStructureConstants

public import Nyll.AlgebraicCurves.Geometry.LocalCoboundarySmallExtension
public import StacksFrontier.RingTheory.WittVector.Approximation

/-!
# Lifting a bounded multiplication table to Witt vectors

At each polynomial degree the successive tables give a sequence of Witt
vectors, extended by zero above the current precision. The Stacks truncation
limit assembles these sequences. All ring identities and degree bounds can
then be checked at finite precision.

The coordinate API below delegates to the shared TableAlgebra implementation.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.FunctionFields.Proofs.Exists_wittVector_lift_of_normalFormOrder

open Polynomial

universe u v

noncomputable section

namespace WittLiftNF

section TableAlgebra

export _root_.TableAlgebra (cst cst_apply sum3_rot sum4_rot cst_comm_of cst_add_left
  cst_add_right cst_smul_left cst_zero_left cst_single_single cst_unit_left)

/-- Structure constants of a commutative unital multiplication table. -/
abbrev Table (R : Type*) [CommRing R] (N : ℕ) :=
  _root_.TableAlgebra.Table R N

namespace Table

export _root_.TableAlgebra.Table (mk γ unit comm assoc)

end Table

variable {R : Type*} [CommRing R] {N : ℕ}

/-- The algebra with the given multiplication table. -/
abbrev TAlg (T : Table R N) := _root_.TableAlgebra.TAlg T

namespace TAlg

export _root_.TableAlgebra.TAlg (mk coord equiv linearEquiv basis coord_add coord_zero
  coord_neg coord_sub coord_smul coord_mk linearEquiv_apply linearEquiv_symm_apply
  coord_sum coord_mul coord_one mul_comm' mul_assoc' one_mul' smul_mul_assoc'
  basis_apply coord_basis basis_repr_apply basis_zero basis_mul_basis_coord
  repr_basis_mul_basis algebraMap_coord eq_sum_coord_smul_basis instAddCommGroup
  instModule instOne instMul instCommRing instAlgebra)

attribute [scoped instance]
  _root_.TableAlgebra.TAlg.instAddCommGroup _root_.TableAlgebra.TAlg.instModule
  _root_.TableAlgebra.TAlg.instOne _root_.TableAlgebra.TAlg.instMul
  _root_.TableAlgebra.TAlg.instCommRing _root_.TableAlgebra.TAlg.instAlgebra

@[scoped ext] theorem ext (T : Table R N) {x y : TAlg T} (h : coord x = coord y) : x = y :=
  _root_.TableAlgebra.TAlg.ext T h

attribute [scoped simp] coord_add coord_zero coord_neg coord_sub coord_smul coord_mk
  linearEquiv_apply linearEquiv_symm_apply coord_mul coord_one

end TAlg

open AlgebraicCurves.Geometry.Proofs.Exists_local_coboundary_of_smallExtension_of_monogenic_fibre in
export LocCobSol (repr_mul_unit repr_mul_comm repr_mul_expand_left repr_mul_expand_right
  repr_mul_assoc tableOfBasis tableOfBasis_γ)

attribute [scoped simp] tableOfBasis_γ

namespace Table

open AlgebraicCurves.Geometry.Proofs.Exists_local_coboundary_of_smallExtension_of_monogenic_fibre in
export LocCobSol.Table (map map_γ)

attribute [scoped simp] map_γ

end Table

end TableAlgebra

section Witt

variable (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [CharP K p] [PerfectRing K p]

local notation "𝕎" => WittVector p

/-- Projection to the initial Witt component. -/
def rho (m : ℕ) : TruncatedWittVector p (m + 1) K →+* K where
  toFun a := a.coeff 0
  map_zero' := by
    rw [← map_zero (WittVector.truncate (p := p) (R := K) (m + 1)),
      WittVector.coeff_truncate, WittVector.zero_coeff]
  map_one' := by
    rw [← map_one (WittVector.truncate (p := p) (R := K) (m + 1)), WittVector.coeff_truncate]
    exact map_one (WittVector.constantCoeff : 𝕎 K →+* K)
  map_add' a b := by
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective (p := p) (m + 1) K a
    obtain ⟨y, rfl⟩ := WittVector.truncate_surjective (p := p) (m + 1) K b
    simp only [← map_add, WittVector.coeff_truncate]
    exact map_add (WittVector.constantCoeff : 𝕎 K →+* K) x y
  map_mul' a b := by
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective (p := p) (m + 1) K a
    obtain ⟨y, rfl⟩ := WittVector.truncate_surjective (p := p) (m + 1) K b
    simp only [← map_mul, WittVector.coeff_truncate]
    exact map_mul (WittVector.constantCoeff : 𝕎 K →+* K) x y

omit [CharP K p] [PerfectRing K p] in
theorem rho_truncate (m : ℕ) (x : 𝕎 K) :
    rho p K m (WittVector.truncate (m + 1) x) = x.coeff 0 :=
  WittVector.coeff_truncate x (0 : Fin (m + 1))

omit [CharP K p] [PerfectRing K p] in
theorem rho_apply (m : ℕ) (x : TruncatedWittVector p (m + 1) K) : rho p K m x = x.coeff 0 := by
  rfl

omit [CharP K p] [PerfectRing K p] in
theorem rho_surjective (m : ℕ) : Function.Surjective (rho p K m) := fun x =>
  ⟨TruncatedWittVector.mk p (fun _ => x), rfl⟩

omit [CharP K p] [PerfectRing K p] in
theorem rho_zero_injective : Function.Injective (rho p K 0) := by
  intro a b eq
  apply TruncatedWittVector.ext
  intro i
  rw [show i = 0 by omega]
  exact eq

/-- At precision one the initial component determines the whole vector. -/
def rhoZeroEquiv : TruncatedWittVector p 1 K ≃+* K where
  toFun := rho p K 0
  invFun x := TruncatedWittVector.mk p (fun _ => x)
  right_inv _ := rfl
  left_inv _ := rho_zero_injective p K rfl
  map_mul' := map_mul (rho p K 0)
  map_add' := map_add (rho p K 0)

omit [CharP K p] [PerfectRing K p] in
theorem rhoZeroEquiv_apply (x : TruncatedWittVector p 1 K) : rhoZeroEquiv p K x = rho p K 0 x := rfl

/-- The homomorphism discarding the last coordinate of a truncated Witt vector. -/
abbrev piT (m : ℕ) : TruncatedWittVector p (m + 2) K →+* TruncatedWittVector p (m + 1) K :=
  TruncatedWittVector.truncate (Nat.le_succ (m + 1))
omit [CharP K p] [PerfectRing K p] in
theorem piT_surjective (m : ℕ) : Function.Surjective (piT p K m) :=
  TruncatedWittVector.truncate_surjective _
omit [CharP K p] [PerfectRing K p] in
theorem rho_piT (m : ℕ) (a : TruncatedWittVector p (m + 2) K) :
    rho p K m (piT p K m a) = rho p K (m + 1) a := by
  exact TruncatedWittVector.coeff_truncate (Nat.le_succ (m + 1)) 0 a

private theorem truncate_power (n : ℕ) :
    (p : TruncatedWittVector p n K) ^ n = 0 := by
  have mem : (p : 𝕎 K) ^ n ∈ RingHom.ker (WittVector.truncate n) := by
    rw [WittVector.mem_ker_truncate, ← WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]
    exact Ideal.mem_span_singleton.mpr dvd_rfl
  simpa only [map_pow, map_natCast] using RingHom.mem_ker.mp mem

theorem truncate_p_pow_mul_eq_zero (m : ℕ) (D : 𝕎 K) :
    WittVector.truncate (m + 2) ((p : 𝕎 K) ^ (m + 2) * D) = 0 := by
  rw [map_mul, map_pow, map_natCast, truncate_power, zero_mul]

theorem piT_eq_zero_iff (m : ℕ) (a : TruncatedWittVector p (m + 2) K) :
    piT p K m a = 0 ↔ ((p : TruncatedWittVector p (m + 2) K) ^ (m + 1)) ∣ a := by
  constructor
  · obtain ⟨x, rfl⟩ := WittVector.truncate_surjective (p := p) (m + 2) K a
    intro eq
    rw [piT, TruncatedWittVector.truncate_wittVector_truncate] at eq
    have mem := RingHom.mem_ker.mpr eq
    rw [WittVector.mem_ker_truncate, ← WittVector.mem_span_p_pow_iff_le_coeff_eq_zero] at mem
    simpa only [map_pow, map_natCast] using
      map_dvd (WittVector.truncate (m + 2)) (Ideal.mem_span_singleton.mp mem)
  · rintro ⟨b, rfl⟩
    rw [map_mul, map_pow, map_natCast, truncate_power, zero_mul]

theorem exists_eq_p_mul_of_rho_piT_eq_zero (m : ℕ) (a : TruncatedWittVector p (m + 2) K)
    (h : rho p K m (piT p K m a) = 0) :
    ∃ D : 𝕎 K, a = WittVector.truncate (m + 2) ((p : 𝕎 K) * D) := by
  have mem : a.out ∈ RingHom.ker (WittVector.constantCoeff : 𝕎 K →+* K) := by
    rw [RingHom.mem_ker, WittVector.constantCoeff_apply]
    rw [rho_piT, rho_apply] at h
    exact (TruncatedWittVector.coeff_out a 0).trans h
  rw [WittVector.ker_constantCoeff] at mem
  obtain ⟨x, eq⟩ := Ideal.mem_span_singleton.mp mem
  refine ⟨x, ?_⟩
  rw [← eq]
  exact (TruncatedWittVector.truncateFun_out a).symm

private theorem divisible_by_p (m : ℕ) (a : TruncatedWittVector p (m + 2) K)
    (h : rho p K m (piT p K m a) = 0) : (p : TruncatedWittVector p (m + 2) K) ∣ a := by
  obtain ⟨x, eq⟩ := exists_eq_p_mul_of_rho_piT_eq_zero p K m a h
  exact ⟨WittVector.truncate (m + 2) x, by rw [eq, map_mul, map_natCast]⟩

theorem p_pow_mul_eq_zero_of_rho_piT_eq_zero (m : ℕ) (a : TruncatedWittVector p (m + 2) K)
    (h : rho p K m (piT p K m a) = 0) :
    (p : TruncatedWittVector p (m + 2) K) ^ (m + 1) * a = 0 := by
  obtain ⟨c, rfl⟩ := divisible_by_p p K m a h
  rw [← mul_assoc, ← pow_succ, truncate_power, zero_mul]

theorem isNilpotent_of_rho_piT_eq_zero (m : ℕ) (a : TruncatedWittVector p (m + 2) K)
    (h : rho p K m (piT p K m a) = 0) : IsNilpotent a := by
  obtain ⟨c, rfl⟩ := divisible_by_p p K m a h
  exact ⟨m + 2, by rw [mul_pow, truncate_power, zero_mul]⟩

omit [CharP K p] [PerfectRing K p] in
theorem truncate_le_refl {m : ℕ} (x : TruncatedWittVector p m K) :
    TruncatedWittVector.truncate (le_refl m) x = x := by
  exact TruncatedWittVector.ext fun i => TruncatedWittVector.coeff_truncate _ i x

omit [CharP K p] [PerfectRing K p] in
private theorem all_precisions {x y : 𝕎 K}
    (eq : ∀ m : ℕ, WittVector.truncate (m + 1) x = WittVector.truncate (m + 1) y) :
    x = y := by
  ext i
  exact WittVector.truncate_eq_truncate_iff.mp (eq i) i (Nat.lt_succ_self i)

omit [CharP K p] [PerfectRing K p] in
theorem eq_of_forall_map_truncate {P Q : (𝕎 K)[X]}
    (h : ∀ m : ℕ, P.map (WittVector.truncate (m + 1)) = Q.map (WittVector.truncate (m + 1))) :
    P = Q := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun t => ?_)
  apply all_precisions p K
  intro m
  rw [← Polynomial.coeff_map, ← Polynomial.coeff_map, h m]

omit [CharP K p] [PerfectRing K p] in
theorem constantCoeff_eq_rho_comp_truncate :
    (WittVector.constantCoeff : 𝕎 K →+* K) = (rho p K 0).comp (WittVector.truncate (0 + 1)) := by
  exact RingHom.ext fun x => (rho_truncate p K 0 x).symm

end Witt

section Tower

variable {p : ℕ} [hp : Fact p.Prime] {K : Type u} [Field K] [IsAlgClosed K] [CharP K p]
  {n : ℕ} {B : Type v} [CommRing B] [IsDomain B] [IsIntegrallyClosed B] [Algebra K[X] B]

local notation "𝕎" => WittVector p

/-- The same bound on multiplication applies over the residue field, at
each finite precision and over the complete Witt ring. -/
abbrev Bounded {R : Type*} [CommRing R] (d : Fin (n + 1) → ℕ)
    (c : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → R[X]) : Prop :=
  ∀ i j k, i ≠ 0 → j ≠ 0 → (c i j k).natDegree ≤ d i + d j - d k

/-- The rows of the matrix give independent characters of the leading table. -/
abbrev SplitLeading (d : Fin (n + 1) → ℕ)
    (c : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → K[X]) : Prop :=
  ∃ rows : Fin (n + 1) → Fin (n + 1) → K,
    IsUnit (Matrix.of rows).det ∧ (∀ r, rows r 0 = 1) ∧
    ∀ r i j, i ≠ 0 → j ≠ 0 →
      rows r i * rows r j = ∑ k, (c i j k).coeff (d i + d j - d k) * rows r k

/-- A polynomial basis, its weights and the two conditions on its structure constants. -/
structure Datum (K : Type u) [Field K] (n : ℕ) (B : Type v) [CommRing B] [Algebra K[X] B] where
  /-- Polynomial frame of the original order. -/
  b : Module.Basis (Fin (n + 1)) K[X] B
  /-- Weights indexing the leading coefficients. -/
  d : Fin (n + 1) → ℕ
  /-- The frame starts with the unit. -/
  hb0 : b 0 = 1
  /-- Weight of the unit. -/
  hd0 : d 0 = 0
  /-- Nonconstant weights. -/
  hd : ∀ i, i ≠ 0 → d i = 1 ∨ d i = 2
  /-- Bounds for products of nonconstant vectors. -/
  hdeg : Bounded d (Table.γ (tableOfBasis b hb0))
  /-- The leading table has a full set of characters. -/
  hinf : SplitLeading d (Table.γ (tableOfBasis b hb0))

variable (p) (D : Datum K n B)

/-- A lift at precision m+1 must define a table with the same weight bounds
and the same reduction as the table of the original frame. -/
structure Good (m : ℕ)
    (γ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (TruncatedWittVector p (m + 1) K)[X]) :
    Prop where
  /-- Multiplication by the first vector. -/
  unit (j k) : γ 0 j k = if j = k then 1 else 0
  /-- Symmetry of each coordinate matrix. -/
  comm (i j k) : γ i j k = γ j i k
  /-- Compatibility of the two ways to contract three factors. -/
  assoc (i j l r) : (∑ k, γ i j k * γ k l r) = ∑ k, γ j l k * γ i k r
  /-- Weights are independent of the precision. -/
  deg : Bounded D.d γ
  /-- The initial component recovers the original table. -/
  red (i j k) : (γ i j k).map (rho p K m) = Table.γ (tableOfBasis D.b D.hb0) i j k

/-- Extend the initial table through the inverse to the first component. -/
def table0 : TableAlgebra.Table ((TruncatedWittVector p 1 K)[X]) n :=
  Table.map (tableOfBasis D.b D.hb0) (Polynomial.mapRingHom (rhoZeroEquiv p K).symm.toRingHom)

omit [IsDomain B] [IsIntegrallyClosed B] in
omit [IsAlgClosed K] [CharP K p] in
theorem table0_γ (i j k : Fin (n + 1)) :
    (_root_.TableAlgebra.Table.γ (table0 p D)) i j k =
      (D.b.repr (D.b i * D.b j) k).map
        ((rhoZeroEquiv p K).symm : K ≃+* TruncatedWittVector p 1 K).toRingHom := rfl
omit [IsDomain B] [IsIntegrallyClosed B] in
omit [IsAlgClosed K] [CharP K p] in
theorem good_table0 : Good p D 0 (_root_.TableAlgebra.Table.γ (table0 p D)) := by
  let T := table0 p D
  refine ⟨T.unit, T.comm, T.assoc, ?_, ?_⟩
  · intro i j k hi hj
    rw [table0_γ]
    exact Polynomial.natDegree_map_le.trans (D.hdeg i j k hi hj)
  · intro i j k
    rw [table0_γ, Polynomial.map_map]
    have inverse : (rho p K 0).comp (rhoZeroEquiv p K).symm.toRingHom = RingHom.id K :=
      RingHom.ext fun a => (rhoZeroEquiv p K).apply_symm_apply a
    rw [inverse, Polynomial.map_id, tableOfBasis_γ]

theorem exists_step (m : ℕ)
    (γ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (TruncatedWittVector p (m + 1) K)[X])
    (hγ : Good p D m γ) :
    ∃ γ' : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (TruncatedWittVector p (m + 2) K)[X],
      Good p D (m + 1) γ' ∧ ∀ i j k, (γ' i j k).map (piT p K m) = γ i j k := by
  obtain ⟨next, unit, comm, assoc, degree, back⟩ :=
    AlgebraicCurve.exists_lift_normalForm_structureConstants_of_smallExtension
      K n B D.b D.d D.hb0 D.hd0 D.hd D.hdeg D.hinf _ _ (piT p K m)
      (piT_surjective p K m) _ (piT_eq_zero_iff p K m)
      (rho p K m) (rho_surjective p K m) (p_pow_mul_eq_zero_of_rho_piT_eq_zero p K m)
      (isNilpotent_of_rho_piT_eq_zero p K m) γ hγ.unit hγ.comm hγ.assoc hγ.deg hγ.red
  refine ⟨next, ⟨unit, comm, assoc, degree, ?_⟩, back⟩
  intro i j k
  refine AddMonoidAlgebra.ext (Finsupp.ext fun t => ?_)
  rw [← hγ.red i j k, ← back i j k, Polynomial.coeff_map, Polynomial.coeff_map,
    Polynomial.coeff_map, rho_piT]

/-- Compatible tables chosen by iteration of the small-extension lifting result. -/
def stage : (m : ℕ) →
    {γ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → (TruncatedWittVector p (m + 1) K)[X] //
      Good p D m γ} :=
  Nat.rec (motive := fun m => {γ // Good p D m γ})
    ⟨_, good_table0 p D⟩ fun m prev =>
      let step := exists_step p D m prev.val prev.property
      ⟨step.choose, step.choose_spec.1⟩

theorem stage_succ_map (m : ℕ) (i j k : Fin (n + 1)) :
    ((stage p D (m + 1)).val i j k).map (piT p K m) = (stage p D m).val i j k := by
  let prev := stage p D m
  exact (exists_step p D m prev.val prev.property).choose_spec.2 i j k

/-- Extend each truncation by zero so that the sequence lives in the complete ring. -/
def approximant (i j k : Fin (n + 1)) (t : ℕ) : ℕ → 𝕎 K
  | 0 => 0
  | m + 1 => (((stage p D m).val i j k).coeff t).out

private theorem recover (m : ℕ) (i j k : Fin (n + 1)) (t : ℕ) :
    WittVector.truncate (m + 1) (approximant p D i j k t (m + 1)) =
      ((stage p D m).val i j k).coeff t :=
  TruncatedWittVector.truncateFun_out _

private theorem stable (i j k : Fin (n + 1)) (t : ℕ) (m : ℕ) :
    WittVector.truncate m (approximant p D i j k t (m + 1)) =
      WittVector.truncate m (approximant p D i j k t m) := by
  cases m with
  | zero => exact TruncatedWittVector.ext fun l => Fin.elim0 l
  | succ m =>
    conv_lhs =>
      rw [← TruncatedWittVector.truncate_wittVector_truncate (Nat.le_succ (m + 1)), recover]
    rw [recover]
    have h := congrArg (fun q : (TruncatedWittVector p (m + 1) K)[X] => q.coeff t)
      (stage_succ_map p D m i j k)
    rw [Polynomial.coeff_map] at h
    exact h

/-- Coefficientwise limit, taken with respect to Witt precision. -/
def wlim (i j k : Fin (n + 1)) (t : ℕ) : 𝕎 K :=
  WittVector.truncLimit p (approximant p D i j k t)

theorem truncate_wlim (m : ℕ) (i j k : Fin (n + 1)) (t : ℕ) :
    WittVector.truncate (m + 1) (wlim p D i j k t) = ((stage p D m).val i j k).coeff t := by
  exact (WittVector.truncate_truncLimit (stable p D i j k t) (m + 1)).trans
    (recover p D m i j k t)

theorem stage_compat (c : ℕ) : ∀ (e : ℕ) (i j k : Fin (n + 1)),
    ((stage p D (c + e)).val i j k).map
        (TruncatedWittVector.truncate (by omega : c + 1 ≤ c + e + 1)) = (stage p D c).val i j k
    := by
  intro e i j k
  refine AddMonoidAlgebra.ext (Finsupp.ext fun t => ?_)
  rw [Polynomial.coeff_map, ← truncate_wlim, ← truncate_wlim,
    TruncatedWittVector.truncate_wittVector_truncate]

theorem coeff_stage_eq (c e : ℕ) (i j k : Fin (n + 1)) (t : ℕ) :
    TruncatedWittVector.coeff ⟨c, by omega⟩ (((stage p D (c + e)).val i j k).coeff t) =
      TruncatedWittVector.coeff (Fin.last c) (((stage p D c).val i j k).coeff t) := by
  rw [← truncate_wlim, ← truncate_wlim, WittVector.coeff_truncate,
    WittVector.coeff_truncate]
  rfl

theorem natDegree_stage_le (m : ℕ) (i j k : Fin (n + 1)) :
    ((stage p D m).val i j k).natDegree ≤ 4 := by
  have data := (stage p D m).property
  have atZero (a : Fin (n + 1)) : ((stage p D m).val 0 a k).natDegree ≤ 4 := by
    rw [data.unit]
    split_ifs <;> simp only [natDegree_one, natDegree_zero, Nat.zero_le]
  by_cases x : i = 0
  · subst i; exact atZero j
  by_cases y : j = 0
  · subst j; rw [data.comm]; exact atZero i
  have di := D.hd i x
  have dj := D.hd j y
  exact (data.deg i j k x y).trans (by omega)

private theorem wlim_vanish (i j k : Fin (n + 1)) (t : ℕ)
    (bound : ∀ m, ((stage p D m).val i j k).natDegree < t) :
    wlim p D i j k t = 0 := by
  apply all_precisions p K
  intro m
  rw [map_zero, truncate_wlim]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (bound m)

/-- The uniform degree bound reduces the inverse limit to five coefficients. -/
def Γlim (i j k : Fin (n + 1)) : (𝕎 K)[X] :=
  ∑ t ∈ Finset.range 5, Polynomial.monomial t (wlim p D i j k t)

theorem coeff_Γlim (i j k : Fin (n + 1)) (t : ℕ) :
    (Γlim p D i j k).coeff t = if t < 5 then wlim p D i j k t else 0 := by
  simp only [Γlim, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply,
    Finset.sum_ite_eq, Finset.mem_range]

private theorem full_coeff (i j k : Fin (n + 1)) (t : ℕ) :
    (Γlim p D i j k).coeff t = wlim p D i j k t := by
  rw [coeff_Γlim]
  split_ifs with small
  · rfl
  · exact (wlim_vanish p D i j k t fun m =>
      lt_of_le_of_lt (natDegree_stage_le p D m i j k) (by omega)).symm

theorem map_truncate_Γlim (m : ℕ) (i j k : Fin (n + 1)) :
    (Γlim p D i j k).map (WittVector.truncate (m + 1)) = (stage p D m).val i j k := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun t => ?_)
  rw [Polynomial.coeff_map, full_coeff, truncate_wlim]

theorem natDegree_Γlim_le (i j k : Fin (n + 1)) (hi : i ≠ 0) (hj : j ≠ 0) :
    (Γlim p D i j k).natDegree ≤ D.d i + D.d j - D.d k := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro t ht
  rw [full_coeff]
  exact wlim_vanish p D i j k t fun m =>
    lt_of_le_of_lt ((stage p D m).property.deg i j k hi hj) (by exact_mod_cast ht)

/-- Check the table laws after every projection from the complete coefficient ring. -/
def tableLim : Table ((𝕎 K)[X]) n where
  γ := Γlim p D
  unit j k := eq_of_forall_map_truncate p K fun m => by
    rw [map_truncate_Γlim]
    by_cases eq : j = k <;>
      simpa only [eq, ite_true, ite_false, Polynomial.map_zero, Polynomial.map_one] using
        (stage p D m).property.unit j k
  comm i j k := eq_of_forall_map_truncate p K fun m =>
    (map_truncate_Γlim p D m i j k).trans (((stage p D m).property.comm i j k).trans
      (map_truncate_Γlim p D m j i k).symm)
  assoc i j l r := eq_of_forall_map_truncate p K fun m => by
    simpa only [Polynomial.map_sum, Polynomial.map_mul, map_truncate_Γlim] using
      (stage p D m).property.assoc i j l r

theorem tableLim_γ (i j k : Fin (n + 1)) :
    (_root_.TableAlgebra.Table.γ (tableLim p D)) i j k = Γlim p D i j k := rfl

theorem map_constantCoeff_Γlim (i j k : Fin (n + 1)) :
    (Γlim p D i j k).map (WittVector.constantCoeff : 𝕎 K →+* K) = D.b.repr (D.b i * D.b j) k := by
  refine Eq.trans ?_ ((stage p D 0).property.red i j k)
  rw [← map_truncate_Γlim p D 0, Polynomial.map_map, constantCoeff_eq_rho_comp_truncate p K]

/-- Reduction of Witt-vector polynomial coefficients to the residue field. -/
abbrev _root_.WittLiftNF.red : (𝕎 K)[X] →+* K[X] := Polynomial.mapRingHom
  (WittVector.constantCoeff : 𝕎 K →+* K)

open _root_.WittLiftNF
omit [IsAlgClosed K] [CharP K p] in
theorem red_apply (f : (𝕎 K)[X]) : red p f = f.map (WittVector.constantCoeff : 𝕎 K →+* K) := rfl

theorem red_Γlim (i j k : Fin (n + 1)) :
    red p ((_root_.TableAlgebra.Table.γ (tableLim p D)) i j k) = D.b.repr (D.b i * D.b j) k :=
  map_constantCoeff_Γlim p D i j k

open scoped TAlg

/-- Reduce the coordinates of the lifted vector, then reconstruct it in the
original polynomial frame. -/
def piFun (x : TAlg (tableLim p D)) : B :=
  D.b.equivFun.symm (fun i => red p (_root_.TableAlgebra.TAlg.coord x i))

private theorem reduced_repr (x : TAlg (tableLim p D)) (k : Fin (n + 1)) :
    D.b.repr (piFun p D x) k = red p (_root_.TableAlgebra.TAlg.coord x k) := by
  rw [← Module.Basis.equivFun_apply, piFun, LinearEquiv.apply_symm_apply]

theorem piFun_add (x y : TAlg (tableLim p D)) : piFun p D (x + y) = piFun p D x + piFun p D y := by
  apply D.b.repr.injective
  apply Finsupp.ext
  intro k
  rw [map_add, add_apply, reduced_repr, reduced_repr, reduced_repr,
    TAlg.coord_add, Pi.add_apply, map_add]

theorem piFun_single (i : Fin (n + 1)) (f : (𝕎 K)[X]) :
    piFun p D (TAlg.mk (Pi.single i f)) = red p f • D.b i := by
  apply D.b.repr.injective
  apply Finsupp.ext
  intro k
  rw [reduced_repr, TAlg.coord_mk, map_smul, D.b.repr_self, smul_apply, smul_eq_mul]
  by_cases eq : k = i
  · subst k; rw [Pi.single_eq_same, Finsupp.single_eq_same, mul_one]
  · rw [Pi.single_eq_of_ne eq, Finsupp.single_eq_of_ne eq, map_zero, mul_zero]

theorem piFun_one : piFun p D 1 = 1 := by
  rw [← TAlg.basis_zero, TAlg.basis_apply, piFun_single, map_one, one_smul, D.hb0]

omit [IsAlgClosed K] [IsDomain B] [IsIntegrallyClosed B] in
theorem b_mul_b (i j : Fin (n + 1)) :
    D.b i * D.b j = ∑ m, D.b.repr (D.b i * D.b j) m • D.b m :=
  (D.b.sum_repr (D.b i * D.b j)).symm

theorem piFun_mul (x y : TAlg (tableLim p D)) :
    piFun p D (x * y) = piFun p D x * piFun p D y := by
  apply D.b.repr.injective
  apply Finsupp.ext
  intro m
  rw [reduced_repr, TAlg.coord_mul, cst_apply]
  conv_rhs =>
    rw [piFun, piFun, Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply,
      Finset.sum_mul_sum]
  simp only [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm, map_smul, smul_apply, smul_eq_mul, map_mul, map_mul,
    red_Γlim]

/-- Ring map obtained by reducing all coordinates and evaluating in the given basis. -/
def piB : TAlg (tableLim p D) →+* B where
  toFun := piFun p D
  map_add' := piFun_add p D
  map_mul' := piFun_mul p D
  map_one' := piFun_one p D
  map_zero' := by
    apply D.b.repr.injective
    apply Finsupp.ext
    intro k
    rw [reduced_repr, map_zero, zero_apply, TAlg.coord_zero, Pi.zero_apply, map_zero]

theorem piB_apply (x : TAlg (tableLim p D)) :
    piB p D x = ∑ i, red p ((_root_.TableAlgebra.TAlg.coord x) i) • D.b i := by
  exact D.b.equivFun_symm_apply (fun i => red p (_root_.TableAlgebra.TAlg.coord x i))

theorem piB_algebraMap (f : (𝕎 K)[X]) :
    piB p D (algebraMap (𝕎 K)[X] (TAlg (tableLim p D)) f) =
      algebraMap K[X] B (f.map (WittVector.constantCoeff : 𝕎 K →+* K)) := by
  apply D.b.repr.injective
  apply Finsupp.ext
  intro k
  change D.b.repr (piFun p D _) k = _
  rw [reduced_repr, TAlg.algebraMap_coord, Algebra.algebraMap_eq_smul_one, ← D.hb0,
    map_smul, D.b.repr_self, smul_apply, smul_eq_mul]
  by_cases eq : k = 0
  · subst k
    rw [Pi.single_eq_same, Finsupp.single_eq_same, mul_one]
    rfl
  · rw [Pi.single_eq_of_ne eq, Finsupp.single_eq_of_ne eq, map_zero, mul_zero]

theorem piB_basis (i : Fin (n + 1)) : piB p D (TAlg.basis (tableLim p D) i) = D.b i := by
  change piFun p D _ = _
  exact (congrArg (piFun p D) (TAlg.basis_apply _ i)).trans
    ((piFun_single p D i 1).trans (by rw [map_one, one_smul]))

theorem natDegree_repr_basis_mul (i j k : Fin (n + 1)) (hi : i ≠ 0) (hj : j ≠ 0) :
    ((TAlg.basis (tableLim p D)).repr
        (TAlg.basis (tableLim p D) i * TAlg.basis (tableLim p D) j) k).natDegree ≤
      D.d i + D.d j - D.d k := by
  simpa only [TAlg.repr_basis_mul_basis, tableLim_γ] using natDegree_Γlim_le p D i j k hi hj

end Tower

end WittLiftNF

end

open Exists_wittVector_lift_of_normalFormOrder.WittLiftNF in
open scoped Exists_wittVector_lift_of_normalFormOrder.WittLiftNF.TAlg in
theorem _root_.AlgebraicCurve.exists_wittVector_lift_of_normalFormOrder
    (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [IsAlgClosed K] [CharP K p]
    (n : ℕ) (B : Type v) [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra K[X] B] (b : Module.Basis (Fin (n + 1)) K[X] B) (d : Fin (n + 1) → ℕ)
    (hb0 : b 0 = 1) (hd0 : d 0 = 0) (hd : ∀ i, i ≠ 0 → d i = 1 ∨ d i = 2)
    (hdeg : ∀ i j k, i ≠ 0 → j ≠ 0 → ((b.repr (b i * b j)) k).natDegree ≤ d i + d j - d k)
    (hinf : ∃ τ : Fin (n + 1) → Fin (n + 1) → K,
      IsUnit (Matrix.det (Matrix.of τ)) ∧
      (∀ j, τ j 0 = 1) ∧
      ∀ j i i', i ≠ 0 → i' ≠ 0 →
        τ j i * τ j i' = ∑ k, ((b.repr (b i * b i')) k).coeff (d i + d i' - d k) * τ j k) :
    ∃ (Bt : Type u) (_ : CommRing Bt) (_ : Algebra (WittVector p K)[X] Bt)
      (bt : Module.Basis (Fin (n + 1)) (WittVector p K)[X] Bt) (π : Bt →+* B),
      bt 0 = 1 ∧
      (∀ i j k, i ≠ 0 → j ≠ 0 → ((bt.repr (bt i * bt j)) k).natDegree ≤ d i + d j - d k) ∧
      (∀ f : (WittVector p K)[X],
        π (algebraMap (WittVector p K)[X] Bt f) =
          algebraMap K[X] B (f.map (WittVector.constantCoeff : WittVector p K →+* K))) ∧
      (∀ i, π (bt i) = b i) := by
  let data : Datum K n B := ⟨b, d, hb0, hd0, hd, hdeg, hinf⟩
  refine ⟨TAlg (tableLim p data), inferInstance, inferInstance, TAlg.basis (tableLim p data),
    piB p data, TAlg.basis_zero _, ?_, ?_, ?_⟩
  · exact natDegree_repr_basis_mul p data
  · exact piB_algebraMap p data
  · exact piB_basis p data

end AlgebraicCurves.FunctionFields.Proofs.Exists_wittVector_lift_of_normalFormOrder
end ProofImplementation
