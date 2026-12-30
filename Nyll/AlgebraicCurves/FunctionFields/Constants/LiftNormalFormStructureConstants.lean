/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.LocalCoboundarySmallExtension
public import Nyll.AlgebraicCurves.Geometry.CoboundaryAtInfinitySmallExtension
public import Nyll.AlgebraicCurves.FunctionFields.AevalSubMemSmulIsMaximal
public import Nyll.AlgebraicCurves.FunctionFields.NormTrace.DiscrNeZeroNormalFormSplit
public import Nyll.AlgebraicCurves.Geometry.MulEqHochschildCoboundary
public import Nyll.AlgebraicCurves.Geometry.BoundedTwoCochainLocalCoboundaries

/-!
# Lifting a normal form across a small extension

A degree-preserving section on polynomials fixes both zero and one, so the
same operation lifts every entry of the table and every correction. We bound
both contractions by ignoring zero products. The shared Hochschild differential
then computes the exact change of the associator over a square-zero kernel.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.FunctionFields.Proofs
namespace Exists_lift_normalForm_structureConstants_of_smallExtension

open Polynomial

universe u v w w'

noncomputable section

open AlgebraicCurves.Geometry.Proofs.Exists_local_coboundary_of_smallExtension_of_monogenic_fibre
open AlgebraicCurves.Geometry.Proofs.Exists_coboundary_at_infinity_of_smallExtension_of_split
open AlgebraicCurves.Geometry.Proofs.Exists_mul_eq_hochschild_coboundary_of_discr_ne_zero.GenH2Sol
  (D2 D2_map pairSum)

namespace SmallExtSol

section LiftPoly

variable {S T : Type*} [CommRing S] [CommRing T]

/-- Assemble a polynomial from a finite vector of lifted coefficients. -/
def liftPoly (s : T → S) (f : T[X]) : S[X] :=
  ∑ i ∈ Finset.range (f.natDegree + 1), monomial i (s (f.coeff i))

theorem coeff_liftPoly (s : T → S) (hs0 : s 0 = 0) (f : T[X]) (t : ℕ) :
    (liftPoly s f).coeff t = s (f.coeff t) := by
  simp only [liftPoly, finsetSum_coeff, coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range]
  split
  · rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), hs0]

theorem map_liftPoly (f' : S →+* T) (s : T → S) (hs0 : s 0 = 0) (hs : ∀ a, f' (s a) = a)
    (f : T[X]) : (liftPoly s f).map f' = f := by
  ext t
  rw [coeff_map]
  exact (congrArg f' (coeff_liftPoly s hs0 f t)).trans (hs _)

theorem natDegree_liftPoly_le (s : T → S) (hs0 : s 0 = 0) (f : T[X]) :
    (liftPoly s f).natDegree ≤ f.natDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun i hi => ?_
  rw [coeff_liftPoly s hs0, coeff_eq_zero_of_natDegree_lt hi, hs0]

/-- Choose a right inverse pointed at the origin. -/
def sect0 (f' : S →+* T) (hf : Function.Surjective f') : T → S := by
  classical
  exact Function.update (Function.surjInv hf) 0 0

theorem sect0_zero (f' : S →+* T) (hf : Function.Surjective f') : sect0 f' hf 0 = 0 := by
  classical
  exact Function.update_self _ _ _

theorem apply_sect0 (f' : S →+* T) (hf : Function.Surjective f') (a : T) :
    f' (sect0 f' hf a) = a := by
  classical
  rcases eq_or_ne a 0 with rfl | ne
  · rw [sect0_zero, map_zero]
  · rw [sect0, Function.update_of_ne ne]
    exact Function.surjInv_eq hf a

export LocCobSol (divε divε_zero mul_divε)

/-- Divide coefficients using the same section as for local corrections. -/
def divPoly (ε : S) (g : S[X]) : S[X] :=
  liftPoly (divε ε) g

theorem coeff_divPoly (ε : S) (g : S[X]) (t : ℕ) : (divPoly ε g).coeff t = divε ε (g.coeff t) := by
  exact coeff_liftPoly _ (divε_zero ε) g t

theorem C_mul_divPoly (ε : S) (g : S[X]) (hg : ∀ t, ε ∣ g.coeff t) : C ε * divPoly ε g = g := by
  ext t
  rw [coeff_C_mul]
  exact (congrArg (ε * ·) (coeff_divPoly ε g t)).trans (mul_divε ε _ (hg t))

theorem natDegree_divPoly_le (ε : S) (g : S[X]) : (divPoly ε g).natDegree ≤ g.natDegree := by
  exact natDegree_liftPoly_le _ (divε_zero ε) g

private theorem sectionPoly [Nontrivial T] (π : S →+* T) (surj : Function.Surjective π) :
    ∃ l : T[X] → S[X], l 0 = 0 ∧ l 1 = 1 ∧ (∀ x, (l x).map π = x) ∧
      ∀ x, (l x).natDegree ≤ x.natDegree := by
  classical
  let s := sect0 π surj
  have zero : s 0 = 0 := sect0_zero π surj
  refine ⟨Function.update (liftPoly s) 1 1, ?_, Function.update_self _ _ _, ?_, ?_⟩
  · rw [Function.update_of_ne zero_ne_one]
    ext i
    rw [coeff_liftPoly s zero, coeff_zero, coeff_zero, zero]
  · intro x
    rcases eq_or_ne x 1 with rfl | ne
    · rw [Function.update_self, Polynomial.map_one]
    · rw [Function.update_of_ne ne]
      exact map_liftPoly π s zero (apply_sect0 π surj) x
  · intro x
    rcases eq_or_ne x 1 with rfl | ne
    · rw [Function.update_self, natDegree_one, natDegree_one]
    · rw [Function.update_of_ne ne]
      exact natDegree_liftPoly_le s zero x

end LiftPoly

section Associator

variable {S : Type*} [CommRing S] {n : ℕ}

private theorem assocBound (d : Fin (n + 1) → ℕ) (hd0 : d 0 = 0)
    (hd : ∀ i, i ≠ 0 → d i = 1 ∨ d i = 2)
    (f : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → S[X])
    (unit : ∀ j k, f 0 j k = if j = k then 1 else 0)
    (comm : ∀ i j k, f i j k = f j i k)
    (bound : ∀ i j k, i ≠ 0 → j ≠ 0 → (f i j k).natDegree ≤ d i + d j - d k)
    (i j l m : Fin (n + 1)) :
    (_root_.InfCobSol.assoc f i j l m).natDegree ≤ d i + d j + d l - d m := by
  have weight (a b k) (nz : f a b k ≠ 0) : (f a b k).natDegree + d k ≤ d a + d b := by
    have deg := InfCobSol.H_of_table d f unit comm bound a b k
    have le := not_lt.mp (mt (InfCobSol.V_of_table d hd0 hd f unit comm a b k) nz)
    omega
  have contraction (a b c) : (∑ k, f a b k * f k c m).natDegree ≤ d a + d b + d c - d m := by
    refine natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
    rcases eq_or_ne (f a b k) 0 with z | u
    · rw [z, zero_mul, natDegree_zero]
      exact Nat.zero_le _
    rcases eq_or_ne (f k c m) 0 with z | v
    · rw [z, mul_zero, natDegree_zero]
      exact Nat.zero_le _
    have first := weight a b k u
    have second := weight k c m v
    exact natDegree_mul_le.trans (by omega)
  unfold _root_.InfCobSol.assoc pairSum
  refine (natDegree_sub_le _ _).trans (max_le (contraction i j l) ?_)
  simp only [comm i, show d i + d j + d l = d j + d l + d i by omega]
  exact contraction j l i

private theorem adjust (e : S[X]) (square : e * e = 0)
    (f g : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → S[X])
    (i j l m : Fin (n + 1)) :
    _root_.InfCobSol.assoc (fun a b c => f a b c + e * g a b c) i j l m =
      _root_.InfCobSol.assoc f i j l m - e * D2 f g i j l m := by
  have expand (a b c d : S[X]) :
      (a + e * b) * (c + e * d) = a * c + e * (a * d + b * c) := by
    rw [add_mul, mul_add, mul_add, mul_mul_mul_comm e b e d, square, zero_mul]
    ring
  simp only [_root_.InfCobSol.assoc, D2, pairSum, expand, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  ring

private theorem annihilator {K : Type*} [Field K] (p : S →+* K) (surj : Function.Surjective p)
    (e : S) (ne : e ≠ 0) (nil : ∀ x, p x = 0 → IsNilpotent x) (x : S) (hx : e * x = 0) :
    p x = 0 := by
  by_contra nz
  obtain ⟨y, hy⟩ := surj (p x)⁻¹
  have hn := nil (1 - x * y) (by
    rw [map_sub, map_one, map_mul, hy, mul_inv_cancel₀ nz, sub_self])
  have unit : IsUnit (x * y) := by simpa only [sub_sub_cancel] using hn.isUnit_one_sub
  exact ne (unit.mul_left_eq_zero.mp (by rw [← mul_assoc, hx, zero_mul]))

private theorem annihilatePoly {K : Type*} [Field K] (p : S →+* K)
    (e : S) (small : ∀ x, p x = 0 → e * x = 0) (f : S[X]) (h : f.map p = 0) :
    C e * f = 0 := by
  ext i
  rw [coeff_C_mul, coeff_zero]
  apply small
  rw [← coeff_map, h, coeff_zero]

end Associator

section Main

variable {K : Type u} [Field K] [IsAlgClosed K] {n : ℕ} {B : Type v} [CommRing B] [IsDomain B]
  [IsIntegrallyClosed B] [Algebra K[X] B]

theorem main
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
    (hsmall : ∀ a : A', ρ (π a) = 0 → ε * a = 0)
    (hnil : ∀ a : A', ρ (π a) = 0 → IsNilpotent a)
    (γ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → A[X])
    (hγ1 : ∀ j k, γ 0 j k = if j = k then 1 else 0)
    (hγc : ∀ i j k, γ i j k = γ j i k)
    (hγa : ∀ i j l m, ∑ k, γ i j k * γ k l m = ∑ k, γ j l k * γ i k m)
    (hγd : ∀ i j k, i ≠ 0 → j ≠ 0 → (γ i j k).natDegree ≤ d i + d j - d k)
    (hγB : ∀ i j k, (γ i j k).map ρ = b.repr (b i * b j) k)
    (hε : ε ≠ 0) :
    ∃ γ' : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → A'[X],
      (∀ j k, γ' 0 j k = if j = k then 1 else 0) ∧
      (∀ i j k, γ' i j k = γ' j i k) ∧
      (∀ i j l m, ∑ k, γ' i j k * γ' k l m = ∑ k, γ' j l k * γ' i k m) ∧
      (∀ i j k, i ≠ 0 → j ≠ 0 → (γ' i j k).natDegree ≤ d i + d j - d k) ∧
      (∀ i j k, (γ' i j k).map π = γ i j k) := by
  classical
  let p := ρ.comp π
  have onto : Function.Surjective p := hρ.comp hπ
  have kills : ∀ x, p x = 0 → ε * x = 0 := hsmall
  have ann := annihilator p onto ε hε hnil
  have pe : π ε = 0 := (hker _).mpr (dvd_refl ε)
  have sq : (C ε : A'[X]) * C ε = 0 := by
    rw [← C_mul, hsmall ε (by rw [pe, map_zero]), C_0]
  have : Nontrivial A := ρ.domain_nontrivial
  obtain ⟨L, l0, l1, reduce, degree⟩ := sectionPoly π hπ
  let f i j k := L (γ i j k)
  have unit (j k) : f 0 j k = if j = k then 1 else 0 := by
    change L (γ 0 j k) = _
    rw [hγ1, apply_ite L, l1, l0]
  have comm (i j k) : f i j k = f j i k := congrArg L (hγc i j k)
  have over (i j k) : (f i j k).map π = γ i j k := reduce _
  have weight (i j k) (hi : i ≠ 0) (hj : j ≠ 0) :
      (f i j k).natDegree ≤ d i + d j - d k := (degree _).trans (hγd i j k hi hj)
  let a i j l m := divPoly ε (_root_.InfCobSol.assoc f i j l m)
  have factor (i j l m) : _root_.InfCobSol.assoc f i j l m = C ε * a i j l m := by
    have zero : (_root_.InfCobSol.assoc f i j l m).map π = 0 := by
      simp only [_root_.InfCobSol.assoc, pairSum, Polynomial.map_sub, Polynomial.map_sum,
        Polynomial.map_mul, over, hγa, sub_self]
    refine (C_mul_divPoly ε _ fun t => (hker _).mp ?_).symm
    rw [← coeff_map, zero, coeff_zero]
  have bound (i j l m) : (a i j l m).natDegree ≤ d i + d j + d l - d m :=
    (natDegree_divPoly_le ε _).trans (assocBound d hd0 hd f unit comm weight i j l m)
  have : Module.Finite K[X] B := Module.Finite.of_basis b
  have : FaithfulSMul K[X] B := by
    constructor
    intro r s eq
    have atZero := congrArg (fun x => b.repr x 0) (eq (b 0))
    simpa only [map_smul, smul_apply, b.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] using atZero
  let T : TableAlgebra.Table K[X] n := LocCobSol.tableOfBasis b hb0
  have disc := AlgebraicCurve.discr_ne_zero_of_normalForm_split K n B b d hb0 hd0 hd hdeg hinf
  obtain ⟨φ, normalized, symm, bounded, eq⟩ :=
    AlgebraicCurve.exists_bounded_two_cochain_of_local_coboundaries K n d hd0 hd T.γ
      T.unit T.comm T.assoc hdeg (fun i j l m => (a i j l m).map p)
      (fun P hP => LocCobSol.main b hb0 A' A π hπ ε hker ρ hρ ann γ hγ1 hγc hγa hγB
        f unit comm over a factor P hP
        (AlgebraicCurve.exists_aeval_sub_mem_smul_of_isMaximal_of_isIntegrallyClosed K B P hP))
      (AlgebraicCurve.exists_coboundary_at_infinity_of_smallExtension_of_split K n B b d
        hb0 hd0 hd hdeg hinf A' A π hπ ε hker ρ hρ ann γ hγ1 hγc hγa hγd hγB
        f unit comm over weight a factor bound)
      (AlgebraicCurve.exists_mul_eq_hochschild_coboundary_of_discr_ne_zero K n B b hb0 disc)
  obtain ⟨M, m0, _, reduceM, degM⟩ := sectionPoly p onto
  let g i j k := M (φ i j k)
  let q := Polynomial.mapRingHom p
  have first : (fun i j k => q (f i j k)) = T.γ := by
    funext i j k
    change (f i j k).map (ρ.comp π) = b.repr (b i * b j) k
    rw [← Polynomial.map_map, over, hγB]
  have second : (fun i j k => q (g i j k)) = φ :=
    funext fun i => funext fun j => funext fun k => reduceM _
  refine ⟨fun i j k => f i j k + C ε * g i j k, ?_, ?_, ?_, ?_, ?_⟩
  · intro j k
    simp only [unit, g, normalized, m0, mul_zero, add_zero]
  · intro i j k
    exact congrArg₂ (· + ·) (comm i j k) (congrArg (fun z => C ε * M z) (symm i j k))
  · intro i j l m
    apply sub_eq_zero.mp
    refine (adjust _ sq f g i j l m).trans ?_
    rw [factor, ← mul_sub]
    apply annihilatePoly p ε kills
    change q (a i j l m - D2 f g i j l m) = 0
    rw [map_sub, D2_map, first, second, sub_eq_zero]
    exact (eq i j l m).symm
  · intro i j k hi hj
    exact (natDegree_add_le _ _).trans (max_le (weight i j k hi hj)
      ((natDegree_C_mul_le _ _).trans ((degM _).trans (bounded i j k hi hj))))
  · intro i j k
    rw [Polynomial.map_add, over, Polynomial.map_mul, map_C, pe, C_0, zero_mul, add_zero]

end Main

end SmallExtSol

end

open AlgebraicCurves.Geometry.Proofs.Exists_local_coboundary_of_smallExtension_of_monogenic_fibre in
open SmallExtSol in
theorem _root_.AlgebraicCurve.exists_lift_normalForm_structureConstants_of_smallExtension
    (K : Type u) [Field K] [IsAlgClosed K]
    (n : ℕ) (B : Type v) [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Algebra K[X] B] (b : Module.Basis (Fin (n + 1)) K[X] B) (d : Fin (n + 1) → ℕ)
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
    (hsmall : ∀ a : A', ρ (π a) = 0 → ε * a = 0)
    (hnil : ∀ a : A', ρ (π a) = 0 → IsNilpotent a)
    (γ : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → A[X])
    (hγ1 : ∀ j k, γ 0 j k = if j = k then 1 else 0)
    (hγc : ∀ i j k, γ i j k = γ j i k)
    (hγa : ∀ i j l m, ∑ k, γ i j k * γ k l m = ∑ k, γ j l k * γ i k m)
    (hγd : ∀ i j k, i ≠ 0 → j ≠ 0 → (γ i j k).natDegree ≤ d i + d j - d k)
    (hγB : ∀ i j k, (γ i j k).map ρ = b.repr (b i * b j) k) :
    ∃ γ' : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → A'[X],
      (∀ j k, γ' 0 j k = if j = k then 1 else 0) ∧
      (∀ i j k, γ' i j k = γ' j i k) ∧
      (∀ i j l m, ∑ k, γ' i j k * γ' k l m = ∑ k, γ' j l k * γ' i k m) ∧
      (∀ i j k, i ≠ 0 → j ≠ 0 → (γ' i j k).natDegree ≤ d i + d j - d k) ∧
      (∀ i j k, (γ' i j k).map π = γ i j k) := by
  rcases eq_or_ne ε 0 with rfl | nonzero
  · have injective : Function.Injective π := by
      refine (injective_iff_map_eq_zero π).mpr fun x hx => ?_
      exact zero_dvd_iff.mp ((hker x).mp hx)
    let inverse := (RingEquiv.ofBijective π ⟨injective, hπ⟩).symm
    let T : TableAlgebra.Table A[X] n := ⟨γ, hγ1, hγc, hγa⟩
    let U : TableAlgebra.Table A'[X] n :=
      LocCobSol.Table.map T (Polynomial.mapRingHom inverse.toRingHom)
    refine ⟨U.γ, U.unit, U.comm, U.assoc,
      fun i j k hi hj => natDegree_map_le.trans (hγd i j k hi hj), fun i j k => ?_⟩
    change ((γ i j k).map inverse.toRingHom).map π = γ i j k
    ext t
    rw [coeff_map, coeff_map]
    exact inverse.symm_apply_apply _
  · exact main b d hb0 hd0 hd hdeg hinf A' A π hπ ε hker ρ hρ hsmall hnil γ hγ1 hγc hγa hγd hγB
      nonzero

end Exists_lift_normalForm_structureConstants_of_smallExtension
end AlgebraicCurves.FunctionFields.Proofs
end ProofImplementation
