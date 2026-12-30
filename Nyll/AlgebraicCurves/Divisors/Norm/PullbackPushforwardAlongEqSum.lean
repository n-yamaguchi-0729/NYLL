/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.NormTrace.OrdNormEqSumFiberOverSeparable
public import Nyll.AlgebraicCurves.Places.Orders.PrescribedOrders
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Nyll.AlgebraicCurves.Divisors.Norm.PullbackPushforwardAlongEqAddNormFormulaAlong
import Nyll.AlgebraicCurves.Places.Restriction.RestrictionComposition
import StacksFrontier.RingTheory.Norm.BaseChangeProduct

/-!
# Base change with finitely many components

Products of separating elements give independent control of the components.
The Stacks norm formulas then apply to this product algebra. At each place
we only need a function whose orders agree with the divisor in one fibre.
-/

public section

namespace AlgebraicCurves.Divisors.Proofs
namespace Divisor_pullbackAlong_pushforwardAlong_eq_sum_of_decomposition

open AlgebraicCurve
open scoped TensorProduct

private theorem onto_pi {R T : Type*} [Field R] [CommRing T] [Algebra R T]
    {ι : Type*} [Finite ι] {Z : ι → Type*} [∀ i, Field (Z i)] [∀ i, Algebra R (Z i)]
    (p : ∀ i, T →ₐ[R] Z i) (onto : ∀ i, Function.Surjective (p i))
    (sep : ∀ i j, i ≠ j → ∃ t, p i t = 0 ∧ p j t ≠ 0) :
    Function.Surjective (AlgHom.pi p) := by
  classical
  let := Fintype.ofFinite ι
  intro y
  have isolate (i : ι) : ∃ t, p i t = y i ∧ ∀ j, j ≠ i → p j t = 0 := by
    have pick (j : ι) : ∃ t, p i t ≠ 0 ∧ (j ≠ i → p j t = 0) := by
      by_cases eq : j = i
      · exact ⟨1, by rw [map_one]; exact one_ne_zero, fun h => (h eq).elim⟩
      obtain ⟨t, hz, hn⟩ := sep j i eq
      exact ⟨t, hn, fun _ => hz⟩
    choose f nz off using pick
    let d := ∏ j, f j
    have hd : p i d ≠ 0 := by
      rw [show d = ∏ j, f j from rfl, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => nz j
    obtain ⟨c, hc⟩ := onto i (y i / p i d)
    refine ⟨c * d, by rw [map_mul, hc, div_mul_cancel₀ _ hd], ?_⟩
    intro j ne
    have zero : p j d = 0 := by
      rw [show d = ∏ k, f k from rfl, map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (off j ne)
    rw [map_mul, zero, mul_zero]
  choose t hit other using isolate
  refine ⟨∑ i, t i, ?_⟩
  funext i
  change p i (∑ j, t j) = y i
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i), hit]
  exact fun j _ ne => other j i ne.symm

private theorem norm_order_on_fibre {K A B : Type*} [Field K] [Field A] [Field B]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B]
    [FiniteDimensional A B] [Algebra.IsSeparable A B]
    (v : Place K A) (D : Divisor K B) {g : B} (nz : g ≠ 0)
    (agree : ∀ w ∈ v.fiberOver B, w.ord g = D w) :
    Divisor.pushforward A D v = v.ord (Algebra.norm A g) := by
  classical
  rw [Place.ord_norm_eq_sum_fiberOver_of_isSeparable v nz, Divisor.pushforward_apply,
    ← Finset.sum_filter]
  have sub : D.support.filter (fun w => w.restrict A = v) ⊆ v.fiberOver B :=
    fun _ h => (Place.mem_fiberOver v).mpr (Finset.mem_filter.mp h).2
  refine Eq.trans ?_ (Finset.sum_subset sub ?_)
  · refine Finset.sum_congr rfl fun w hw => ?_
    rw [agree w ((Place.mem_fiberOver v).mpr (Finset.mem_filter.mp hw).2), mul_comm]
  · intro w hw missing
    have off : w ∉ D.support :=
      fun h => missing (Finset.mem_filter.mpr ⟨h, (Place.mem_fiberOver v).mp hw⟩)
    rw [agree w hw, Finsupp.notMem_support_iff.mp off, mul_zero]

private theorem order_product {K B : Type*} [Field K] [Field B] [Algebra K B]
    (v : Place K B) {n : ℕ} (f : Fin n → B) (nz : ∀ i, f i ≠ 0) :
    v.ord (∏ i, f i) = ∑ i, v.ord (f i) := by
  induction n with
  | zero => simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, Place.ord_one]
  | succ n ih =>
    have tail : (∏ i : Fin n, f i.succ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => nz i.succ
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, Place.ord_mul _ (nz 0) tail,
      ih (fun i => f i.succ) (fun i => nz i.succ)]

theorem _root_.AlgebraicCurve.Divisor.pullbackAlong_pushforwardAlong_eq_sum_of_decomposition
    {K F F₁ F₂ : Type} [Field K] [Field F] [Field F₁] [Field F₂]
    [Algebra K F] [Algebra K F₁] [Algebra K F₂] [CharZero K]
    [HasPrincipalDivisors K F₁]
    (φ : F →ₐ[K] F₁) (ψ' : F →ₐ[K] F₂)
    (hφ : φ.toRingHom.IsIntegral) (hψ' : ψ'.toRingHom.IsIntegral)
    (hφfin : FiniteAlong K φ) (hψ'fin : FiniteAlong K ψ')
    (n : ℕ) (Z : Fin n → Type)
    [∀ i, Field (Z i)] [∀ i, Algebra K (Z i)] [∀ i, HasPrincipalDivisors K (Z i)]
    (u : ∀ i, F₁ →ₐ[K] Z i) (u' : ∀ i, F₂ →ₐ[K] Z i)
    (hsq : ∀ i, (u i).comp φ = (u' i).comp ψ')
    (hu : ∀ i, (u i).toRingHom.IsIntegral) (hu' : ∀ i, (u' i).toRingHom.IsIntegral)
    (hufin : ∀ i, FiniteAlong K (u i)) (hu'fin : ∀ i, FiniteAlong K (u' i))
    (hgen : ∀ i, IntermediateField.adjoin K (Set.range (u i) ∪ Set.range (u' i)) = ⊤)
    (hdeg : ∑ i, finrankAlong K (u' i) = finrankAlong K φ)
    (hsep : ∀ i j, i ≠ j → ∃ t : F₁ ⊗[K] F₂,
      Algebra.TensorProduct.productMap (u i) (u' i) t = 0 ∧
      Algebra.TensorProduct.productMap (u j) (u' j) t ≠ 0)
    (D : Divisor K F₂) :
    Divisor.pullbackAlong φ hφ (Divisor.pushforwardAlong ψ' hψ' D)
      = ∑ i, Divisor.pushforwardAlong (u i) (hu i)
          (Divisor.pullbackAlong (u' i) (hu' i) D) := by
  classical
  let : Algebra F F₂ := algebraAlong ψ'
  let : Algebra F F₁ := algebraAlong φ
  have : IsScalarTower K F F₂ := isScalarTower_along ψ'
  have : IsScalarTower K F F₁ := isScalarTower_along φ
  have : FiniteDimensional F F₂ := hψ'fin
  have : FiniteDimensional F F₁ := hφfin
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : CharZero F₁ := charZero_of_injective_algebraMap (algebraMap K F₁).injective
  let : ∀ i, Algebra F (Z i) := fun i => algebraAlong ((u i).comp φ)
  let : ∀ i, Algebra F₂ (Z i) := fun i => algebraAlong (u' i)
  let : ∀ i, Algebra F₁ (Z i) := fun i => algebraAlong (u i)
  have : ∀ i, IsScalarTower K F (Z i) := fun i => isScalarTower_along ((u i).comp φ)
  have : ∀ i, IsScalarTower K F₂ (Z i) := fun i => isScalarTower_along (u' i)
  have : ∀ i, IsScalarTower K F₁ (Z i) := fun i => isScalarTower_along (u i)
  have : ∀ i, IsScalarTower F F₂ (Z i) :=
    fun i => IsScalarTower.of_algebraMap_eq (fun x => AlgHom.congr_fun (hsq i) x)
  have : ∀ i, IsScalarTower F F₁ (Z i) :=
    fun _ => IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : ∀ i, FiniteDimensional F₂ (Z i) := hu'fin
  have : ∀ i, FiniteDimensional F₁ (Z i) := hufin
  have : ∀ i, FiniteDimensional F (Z i) := fun i => Module.Finite.trans F₁ (Z i)
  let p (i : Fin n) : F₁ ⊗[F] F₂ →ₐ[F₁] Z i :=
    Algebra.TensorProduct.lift (Algebra.ofId F₁ (Z i))
      (IsScalarTower.toAlgHom F F₂ (Z i)) (fun _ _ => Commute.all _ _)
  have eval (i : Fin n) (x : F₂) : p i (1 ⊗ₜ[F] x) = u' i x := by
    unfold p
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul] ; rfl
  have surj (i : Fin n) : Function.Surjective (p i) := by
    have full : (p i).range = ⊤ := by
      open Divisor_pullbackAlong_pushforwardAlong_eq_add_of_normFormulaAlong in
        apply AlgebraicCurve.BaseChangeTwo.subalgebra_eq_top_of_adjoin_eq_top
          (u i) (hufin i) (Set.range (u' i)) (hgen i)
      rintro _ ⟨x, rfl⟩
      exact ⟨1 ⊗ₜ[F] x, eval i x⟩
    intro z
    change z ∈ (p i).range
    rw [full]
    exact Algebra.mem_top
  let q := Algebra.TensorProduct.productMap
    ((Algebra.TensorProduct.includeLeft : F₁ →ₐ[F] F₁ ⊗[F] F₂).restrictScalars K)
    ((Algebra.TensorProduct.includeRight : F₂ →ₐ[F] F₁ ⊗[F] F₂).restrictScalars K)
  have commute (i : Fin n) (t : F₁ ⊗[K] F₂) :
      p i (q t) = Algebra.TensorProduct.productMap (u i) (u' i) t := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | tmul a b =>
      unfold q
      rw [Algebra.TensorProduct.productMap_apply_tmul,
        Algebra.TensorProduct.productMap_apply_tmul, map_mul]
      exact congrArg₂ (· * ·) ((p i).commutes a) (eval i b)
  have onto : Function.Surjective (AlgHom.pi p) := by
    apply onto_pi p surj
    intro i j ne
    obtain ⟨t, hi, hj⟩ := hsep i j ne
    exact ⟨q t, (commute i t).trans hi, (commute j t).symm ▸ hj⟩
  have dim : Module.finrank F₁ (F₁ ⊗[F] F₂) = Module.finrank F₁ (∀ i, Z i) := by
    rw [Module.finrank_baseChange, Module.finrank_pi_fintype]
    apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := F) (M := F₁))
    have count : ∑ i, Module.finrank F₂ (Z i) = Module.finrank F F₁ := hdeg
    conv_lhs => rw [mul_comm, ← count, Finset.mul_sum]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.finrank_mul_finrank, Module.finrank_mul_finrank]
  let e := AlgEquiv.ofBijective (AlgHom.pi p)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim
      (f := (AlgHom.pi p).toLinearMap)).mpr onto, onto⟩
  have factor (g : F₂) : algebraMap F F₁ (Algebra.norm F g) =
      ∏ i, Algebra.norm F₁ (algebraMap F₂ (Z i) g) := by
    rw [← Stacks.Norm.norm_tmul_one (A := F₁) g,
      ← Algebra.norm_eq_of_algEquiv e (1 ⊗ₜ[F] g), Stacks.Norm.norm_pi_apply]
    exact Finset.prod_congr rfl fun i _ => congrArg (Algebra.norm F₁) (eval i g)
  have : PerfectField F := PerfectField.ofCharZero
  have : PerfectField F₁ := PerfectField.ofCharZero
  have : Algebra.IsSeparable F F₂ := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : ∀ i, Algebra.IsSeparable F₁ (Z i) :=
    fun _ => Algebra.IsAlgebraic.isSeparable_of_perfectField
  change Divisor.pullback F₁ (Divisor.pushforward F D) =
    ∑ i, Divisor.pushforward F₁ (Divisor.pullback (Z i) D)
  ext v
  obtain ⟨g, nz, agree⟩ := Place.exists_forall_ord_eq ((v.restrict F).fiberOver F₂)
    (fun w => D w)
  have nz' (i : Fin n) : algebraMap F₂ (Z i) g ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F₂ (Z i)).injective).mpr nz
  rw [Divisor.pullback_apply, norm_order_on_fibre _ D nz agree, ← Place.ord_restrict,
    factor, order_product v (fun i => Algebra.norm F₁ (algebraMap F₂ (Z i) g))
      (fun i => Algebra.norm_ne_zero_iff.mpr (nz' i)), sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  symm
  apply norm_order_on_fibre v _ (nz' i)
  intro W hW
  have base : W.restrict F₂ ∈ (v.restrict F).fiberOver F₂ := by
    rw [Place.mem_fiberOver, ← (Place.mem_fiberOver v).mp hW,
      Place.restrict_restrict_eq_restrict, Place.restrict_restrict_eq_restrict]
  rw [Place.ord_restrict, agree _ base, Divisor.pullback_apply]

end AlgebraicCurves.Divisors.Proofs.Divisor_pullbackAlong_pushforwardAlong_eq_sum_of_decomposition
