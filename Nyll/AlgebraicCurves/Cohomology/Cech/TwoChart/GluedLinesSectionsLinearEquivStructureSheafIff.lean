/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Units
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.GluedLines
import all Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.FinrankH0SubFinrankH1GluedLinesSections

/-! # Triviality detected by a common generator

On the finite chart, interpolation supplies a section with first coordinate one.
The second coordinate of the generator is tested modulo the node equations.
Both coordinates must therefore be polynomial units. At infinity one tests
the leading coefficients independently, correcting the second component
strictly below its leading term.
-/

public noncomputable section

open LaurentPolynomial
open AlgebraicCurves.Cohomology.Cech.Proofs.GluedLinesH0OneH1Zero.TwoChartCech.GluedLinesMain

universe u
namespace TwoChartCech
open Nodes

variable {k : Type u} [Field k] {s : ℕ} {a b lam : Fin s → kˣ}

private theorem frame_factor {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    (g : M ≃ₗ[A] A) (x : M) : x = g x • g.symm 1 := by
  apply g.injective
  rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]

private theorem polynomial_factor {x y : k[T;T⁻¹]} (hx : x ∈ polyPart k)
    (hy : y ∈ polyPart k) (h : y * x = 1) : ∃ c : kˣ, x = C c.val := by
  have e : trunc y * trunc x = 1 := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, map_one, toLaurent_trunc_of_mem_polyPart hx,
      toLaurent_trunc_of_mem_polyPart hy, h]
  have unit : IsUnit (trunc x) := isUnit_of_mul_isUnit_right
    (show IsUnit (trunc y * trunc x) by rw [e]; exact isUnit_one)
  obtain ⟨c, hc, eq⟩ := Polynomial.isUnit_iff.mp unit
  refine ⟨hc.unit, ?_⟩
  change x = C c
  rw [← Polynomial.toLaurent_C, eq, toLaurent_trunc_of_mem_polyPart hx]

private theorem eval_constant (u : kˣ) (c : k) : levalUnit k u (C c) = c :=
  LaurentPolynomial.eval₂_C _ _ c

private theorem frame_coordinates (hb : Function.Injective b) {w : Pair k}
    (hw : w ∈ positive a b lam)
    (gen : ∀ z ∈ positive a b lam, ∃ q : Pair k, q ∈ (polyPart k).prod (polyPart k) ∧
      z = q * w) : ∃ c d : kˣ, w.1 = C c.val ∧ w.2 = C d.val := by
  obtain ⟨p, hp⟩ := interpolate b hb (n := (s : ℤ) - 1) (by omega) (fun i => ((lam i)⁻¹).val)
  have first : GluedCond a b lam (1, embed k _ p) := by
    intro i
    change levalUnit k (a i) 1 = (lam i : k) * levalUnit k (b i) (embed k _ p)
    rw [map_one, hp, Units.mul_inv]
  obtain ⟨q, hq, eq⟩ := gen (1, embed k _ p)
    ⟨first, (polyPart k).one_mem, toLaurent_mem_polyPart p.val⟩
  obtain ⟨c, hc⟩ := polynomial_factor hw.2.1 hq.1 (congrArg Prod.fst eq.symm)
  obtain ⟨r, hr⟩ := interpolate b hb (n := (s : ℤ) - 1) (by omega)
    (fun i => (lam i : k) * (c⁻¹).val)
  have second : GluedCond a b lam (0, 1 - embed k _ r * w.2) := by
    intro i
    have hi := hw.1 i
    erw [hc, eval_constant] at hi
    change levalUnit k (a i) 0 = (lam i : k) * levalUnit k (b i) (1 - embed k _ r * w.2)
    rw [map_zero, map_sub, map_one, map_mul, hr, mul_right_comm, ← hi, Units.mul_inv,
      sub_self, mul_zero]
  obtain ⟨v, hv, he⟩ := gen (0, 1 - embed k _ r * w.2) ⟨second, (polyPart k).zero_mem,
    (polyPart k).sub_mem (polyPart k).one_mem
      ((polyPart k).mul_mem (toLaurent_mem_polyPart r.val) hw.2.2)⟩
  have id : 1 - embed k _ r * w.2 = v.2 * w.2 := congrArg Prod.snd he
  obtain ⟨d, hd⟩ := polynomial_factor hw.2.2
    ((polyPart k).add_mem hv.2 (show embed k _ r ∈ polyPart k from toLaurent_mem_polyPart r.val))
    (by erw [add_mul, ← id, sub_add_cancel])
  exact ⟨c, d, hc, hd⟩

private theorem constant_bound {n : ℤ} {c : kˣ} (h : C c.val ∈ upper k n) : 0 ≤ n := by
  by_contra! hn
  have eq := (upper_iff _ _).mp h 0 hn
  rw [← single_eq_C, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at eq
  exact c.ne_zero eq

private theorem monomial_bound (k : Type u) [Field k] (n : ℤ) : T n ∈ upper k n := by
  change (T n * T (-n) : k[T;T⁻¹]) ∈ invPolyPart k
  rw [← T_add, add_neg_cancel, T_zero]
  exact (invPolyPart k).one_mem

private theorem leading_term (k : Type u) [Field k] (n : ℤ) :
    (T n : k[T;T⁻¹]).coeff n = 1 := by
  change (AddMonoidAlgebra.single n (1 : k)).coeff n = 1
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]

private theorem twists_nonpos (hb : Function.Injective b) {n m : ℤ}
    (bound : ∀ z ∈ infinity a b lam n m, z ∈ (invPolyPart k).prod (invPolyPart k)) :
    n ≤ 0 ∧ m ≤ 0 := by
  obtain ⟨q, hq, eq⟩ := correction b hb m
    (fun i => ((lam i)⁻¹).val * levalUnit k (a i) (T n))
  have first : GluedCond a b lam (T n, q) := by
    intro i
    change levalUnit k (a i) (T n) = (lam i : k) * levalUnit k (b i) q
    rw [eq, ← mul_assoc, Units.mul_inv, one_mul]
  obtain ⟨p, hp, ep⟩ := correction b hb (m - 1) (fun i => levalUnit k (b i) (T m))
  have second : GluedCond a b lam (0, T m - p) := by
    intro i
    change levalUnit k (a i) 0 = (lam i : k) * levalUnit k (b i) (T m - p)
    rw [map_zero, map_sub, ep, sub_self, mul_zero]
  have h := bound (T n, q) ⟨first, monomial_bound k n, hq⟩
  have h' := bound (0, T m - p) ⟨second, (upper k n).zero_mem,
    (upper k m).sub_mem (monomial_bound k m) (upper_mono (by omega : m - 1 ≤ m) hp)⟩
  refine ⟨h.1 n (Finsupp.mem_support_iff.mpr ((leading_term k n).trans_ne one_ne_zero)),
    h'.2 m (Finsupp.mem_support_iff.mpr ?_)⟩
  change (T m : k[T;T⁻¹]).coeff m - p.coeff m ≠ 0
  rw [leading_term,
    (upper_iff _ _).mp hp m (by omega), sub_zero]
  exact one_ne_zero


private def multiplyFrame (A : Subalgebra k (Pair k)) (M : Submodule ↥A (Pair k))
    (u v : Pair k) (inv : u * v = 1) (mem : ∀ z, z ∈ M ↔ z * u ∈ A) :
    ↥M ≃ₗ[A] ↥A where
  toFun x := ⟨x.val * u, (mem _).mp x.property⟩
  invFun y := ⟨y.val * v, (mem _).mpr (by
    rw [mul_assoc, mul_comm v, inv, mul_one]
    exact y.property)⟩
  left_inv x := Subtype.ext (show x.val * u * v = x.val by rw [mul_assoc, inv, mul_one])
  right_inv y := Subtype.ext (show y.val * v * u = y.val by
    rw [mul_assoc, mul_comm v, inv, mul_one])
  map_add' x y := Subtype.ext (add_mul x.val y.val u)
  map_smul' r x := Subtype.ext (mul_assoc r.val x.val u)

private theorem preserve_chart (A : Subalgebra k k[T;T⁻¹]) (c : kˣ) (z : Pair k) :
    z ∈ A.prod A ↔ z * (1, C c.val) ∈ A.prod A := by
  have mul (d : kˣ) : (1, C d.val) ∈ A.prod A :=
    ⟨A.one_mem, A.algebraMap_mem d.val⟩
  refine ⟨fun h => (A.prod A).mul_mem h (mul c), fun h => ?_⟩
  have eq : (1, C c.val) * (1, C (c⁻¹).val) = (1 : Pair k) :=
    Prod.ext (one_mul _) (by change C c.val * C (c⁻¹).val = 1; rw [← map_mul, Units.mul_inv,
      map_one])
  have e := (A.prod A).mul_mem h (mul c⁻¹)
  rw [mul_assoc, eq, mul_one] at e
  exact e

theorem gluedLinesSections_nonempty_linearEquiv_structureSheaf_iff (k : Type u)
  [Field k] {s : ℕ}
    (a b : Fin s → kˣ) (hb : Function.Injective b) (lam : Fin s → kˣ) (n m : ℤ) :
    let := (gluedLinesSections k a b lam n m).M0_moduleA
    let := (gluedLinesSections k a b lam n m).M1_moduleA
    let := (gluedLinesSections k a b lam n m).M01_moduleA
    (∃ (g₀ : (gluedLinesSections k a b lam n m).M0 ≃ₗ[(gluedLinesCover k a b).A0] (gluedLinesCover
      k a b).structureSheaf.M0)
       (g₁ : (gluedLinesSections k a b lam n m).M1 ≃ₗ[(gluedLinesCover k a b).A1] (gluedLinesCover
         k a b).structureSheaf.M1)
       (g₀₁ : (gluedLinesSections k a b lam n m).M01 ≃ₗ[(gluedLinesCover k a b).A01]
         (gluedLinesCover k a b).structureSheaf.M01),
       (∀ t, g₀₁ ((gluedLinesSections k a b lam n m).r0 t) = (gluedLinesCover k a
         b).structureSheaf.r0 (g₀ t)) ∧
       (∀ t, g₀₁ ((gluedLinesSections k a b lam n m).r1 t) = (gluedLinesCover k a
         b).structureSheaf.r1 (g₁ t)))
     ↔ (n = 0 ∧ m = 0 ∧ ∀ i j, lam i = lam j) := by
  let := (gluedLinesSections k a b lam n m).M0_moduleA
  let := (gluedLinesSections k a b lam n m).M1_moduleA
  constructor
  · rintro ⟨g₀, g₁, g₀₁, h₀, h₁⟩
    let w : Pair k := (g₀.symm 1).val
    have common : (g₁.symm 1).val = w := by
      have e : (gluedLinesSections k a b lam n m).r1 (g₁.symm 1) =
          (gluedLinesSections k a b lam n m).r0 (g₀.symm 1) := by
        apply g₀₁.injective
        rw [h₁, h₀, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
        simp only [Cover.structureSheaf, Units.val_one, one_smul]
        rfl
      exact congrArg Subtype.val e
    have hw : w ∈ positive a b lam := (g₀.symm 1).property
    have inf : w ∈ infinity a b lam n m := common ▸ (g₁.symm 1).property
    obtain ⟨c, d, hc, hd⟩ := frame_coordinates hb hw (by
      intro z hz
      let x : ↥(gluedLinesM0 k a b lam) := ⟨z, hz⟩
      exact ⟨(g₀ x).val, (g₀ x).property.2, congrArg Subtype.val (frame_factor g₀ x)⟩)
    have wnd : w ∈ (invPolyPart k).prod (invPolyPart k) := by
      change w.1 ∈ invPolyPart k ∧ w.2 ∈ invPolyPart k
      rw [hc, hd]
      exact ⟨(invPolyPart k).algebraMap_mem _, (invPolyPart k).algebraMap_mem _⟩
    obtain ⟨hn, hm⟩ := twists_nonpos (a := a) (lam := lam) hb (n := n) (m := m) (by
      intro z hz
      let x : ↥(gluedLinesM1 k a b lam n m) := ⟨z, hz⟩
      have e : z = (g₁ x).val * (g₁.symm 1).val :=
        congrArg Subtype.val (frame_factor g₁ x)
      rw [e, common]
      exact ((invPolyPart k).prod (invPolyPart k)).mul_mem (g₁ x).property.2 wnd)
    have rel (i) : (c : k) = (lam i : k) * (d : k) := by
      have hi := hw.1 i
      rw [hc, hd, eval_constant, eval_constant] at hi
      exact hi
    exact ⟨le_antisymm hn (constant_bound (c := c) (hc ▸ inf.2.1)),
      le_antisymm hm (constant_bound (c := d) (hd ▸ inf.2.2)),
      fun i j => Units.ext (mul_right_cancel₀ d.ne_zero ((rel i).symm.trans (rel j)))⟩
  · rintro ⟨rfl, rfl, same⟩
    obtain ⟨c, fixed⟩ : ∃ c : kˣ, ∀ i, lam i = c := by
      rcases isEmpty_or_nonempty (Fin s) with empty | ⟨⟨j⟩⟩
      · exact ⟨1, fun i => (empty.false i).elim⟩
      · exact ⟨lam j, fun i => same i j⟩
    let u : Pair k := (1, C c.val)
    let v : Pair k := (1, C (c⁻¹).val)
    have inv : u * v = 1 :=
      Prod.ext (one_mul _) (by
        change C c.val * C (c⁻¹).val = 1
        rw [← map_mul, Units.mul_inv, map_one])
    have cond (z : Pair k) : GluedCond a b lam z ↔ z * u ∈ gluedLinesOverlap k a b := by
      change (∀ i, levalUnit k (a i) z.1 = (lam i : k) * levalUnit k (b i) z.2) ↔
        ∀ i, levalUnit k (a i) (z.1 * 1) = levalUnit k (b i) (z.2 * C c.val)
      exact forall_congr' fun i => by rw [mul_one, map_mul, eval_constant, fixed, mul_comm]
    refine ⟨multiplyFrame _ (gluedLinesM0 k a b lam) u v inv
      (fun z => and_congr (cond z) (preserve_chart (polyPart k) c z)),
      multiplyFrame _ (gluedLinesM1 k a b lam 0 0) u v inv ?_,
      multiplyFrame _ (gluedLinesM01 k a b lam) u v inv cond, fun _ => rfl, ?_⟩
    · intro z
      refine and_congr (cond z) ?_
      change z * (T (-0), T (-0)) ∈ (invPolyPart k).prod (invPolyPart k) ↔ _
      rw [neg_zero, T_zero, show ((1, 1) : Pair k) = 1 from rfl, mul_one]
      exact preserve_chart (invPolyPart k) c z
    · intro x
      simp only [Cover.structureSheaf, Units.val_one, one_smul]
      rfl

end TwoChartCech
