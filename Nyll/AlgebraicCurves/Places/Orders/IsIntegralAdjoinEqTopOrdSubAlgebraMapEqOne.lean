/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Places.ValuationRings.OverDVR
public import Nyll.AlgebraicCurves.Places.Basic
public import Nyll.AlgebraicCurves.Places.Ramification.LeOrdIffMemPowFiberCenter
public import Nyll.AlgebraicCurves.Divisors.Maps.Maps

import Mathlib.RingTheory.DedekindDomain.Factorization
import StacksFrontier.FieldTheory.IntegralPrimitiveElement

/-!
# A primitive element vanishing simply at a chosen place

Use a primitive integral direction over the local base. The generator of
the selected prime modulo the square of a base parameter can be varied
in that direction without changing the ideal it generates modulo that
square. This preserves the orders throughout the fibre.
-/

@[expose] public section

section ProofImplementation

namespace AlgebraicCurves.Places.Proofs
namespace Place_exists_isIntegral_adjoin_eq_top_ord_sub_algebraMap_eq_one

noncomputable section

open _root_.AlgebraicCurve
open _root_.IsLocalRing

namespace AlgebraicCurve
open _root_.AlgebraicCurve
namespace AdaptedPrimitiveProof
open _root_.AlgebraicCurve

section PlaceFacts

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem ord_add_eq_of_lt (v : Place K F) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : v.ord a < v.ord b) : a + b ≠ 0 ∧ v.ord (a + b) = v.ord a :=
  ⟨fun e => h.ne (by rw [eq_neg_of_add_eq_zero_left e, v.ord_neg]),
    v.ord_add_eq_of_lt ha hb h⟩

theorem ord_add_eq_of_lt' (v : Place K F) {a b : F} (ha : a ≠ 0)
    (h : b = 0 ∨ v.ord a < v.ord b) : a + b ≠ 0 ∧ v.ord (a + b) = v.ord a := by
  rcases eq_or_ne b 0 with rfl | nz
  · simpa only [add_zero] using And.intro ha (Eq.refl (v.ord a))
  exact ord_add_eq_of_lt v ha nz (h.resolve_left nz)

end PlaceFacts

section Fibre

variable {K E F : Type*} [Field K] [Field E] [Field F] [Algebra K E] [Algebra K F] [Algebra E F]
  [IsScalarTower K E F] [FiniteDimensional E F] [Algebra.IsSeparable E F]

variable (v : Place K E)

/-- Embed a constant in the normalization. -/
def kC (a : K) : Place.integralClosureAt F v :=
  ⟨algebraMap K F a, by
    change IsIntegral v.toValuationSubring (algebraMap K F a)
    rw [IsScalarTower.algebraMap_apply K E F]
    exact isIntegral_algebraMap (A := F) (x := (⟨algebraMap K E a, v.algebraMap_mem' a⟩ :
      v.toValuationSubring))⟩

omit [FiniteDimensional E F] [Algebra.IsSeparable E F] in
theorem algebraMap_kC (a : K) :
    algebraMap (Place.integralClosureAt F v) F (kC (F := F) v a) = algebraMap K F a := rfl

variable {v}

private theorem order_one {w : Place K F} (hw : w.restrict E = v)
    {x : Place.integralClosureAt F v} (inside : x ∈ (Place.fiberCenter F v hw).asIdeal)
    (outside : x ∉ (Place.fiberCenter F v hw).asIdeal ^ 2) :
    w.ord (algebraMap (Place.integralClosureAt F v) F x) = 1 := by
  have nz : x ≠ 0 := fun eq => outside (eq.symm ▸ zero_mem _)
  have pos := (Place.mem_fiberCenter_iff_ord_pos hw nz).mp inside
  have upper := mt (Place.le_ord_iff_mem_pow_fiberCenter hw nz 2).mp outside
  omega

theorem exists_uniformizer_mem {w : Place K F} (hw : w.restrict E = v) :
    ∃ π : Place.integralClosureAt F v,
      π ∈ (Place.fiberCenter F v hw).asIdeal ∧
      w.ord (algebraMap (Place.integralClosureAt F v) F π) = 1 := by
  let p := Place.fiberCenter F v hw
  obtain ⟨a, lo, hi⟩ :=
    Ideal.exists_mem_pow_notMem_pow_succ p.asIdeal p.ne_bot p.isPrime.ne_top 1
  rw [pow_one] at lo
  exact ⟨a, lo, order_one hw lo hi⟩

private theorem order_bound {w : Place K F} (hw : w.restrict E = v)
    {x : Place.integralClosureAt F v} {n : ℕ}
    (hx : x ∈ (Place.fiberCenter F v hw).asIdeal ^ n) :
    algebraMap (Place.integralClosureAt F v) F x = 0 ∨
      (n : ℤ) ≤ w.ord (algebraMap (Place.integralClosureAt F v) F x) :=
  (eq_or_ne x 0).imp (fun eq => by rw [eq, map_zero])
    fun nz => (Place.le_ord_iff_mem_pow_fiberCenter hw nz n).mpr hx

theorem two_le_ord_of_mem_sq {w : Place K F} (hw : w.restrict E = v)
    {r : Place.integralClosureAt F v} (hr : r ∈ (Place.fiberCenter F v hw).asIdeal ^ 2) :
    algebraMap (Place.integralClosureAt F v) F r = 0 ∨
      2 ≤ w.ord (algebraMap (Place.integralClosureAt F v) F r) :=
  order_bound hw hr

theorem one_le_ord_of_mem {w : Place K F} (hw : w.restrict E = v)
    {r : Place.integralClosureAt F v} (hr : r ∈ (Place.fiberCenter F v hw).asIdeal) :
    algebraMap (Place.integralClosureAt F v) F r = 0 ∨
      1 ≤ w.ord (algebraMap (Place.integralClosureAt F v) F r) :=
  order_bound hw (n := 1) (by rw [pow_one]; exact hr)

end Fibre

section Construction

variable {K E F : Type*} [Field K] [Field E] [Field F] [Algebra K E] [Algebra K F] [Algebra E F]
  [IsScalarTower K E F] [Infinite K] [FiniteDimensional E F] [Algebra.IsSeparable E F]

private theorem primitive_shift (v : Place K E) (a : Place.integralClosureAt F v)
    (d : v.toValuationSubring) (hd : d ≠ 0) :
    ∃ b : Place.integralClosureAt F v,
      IntermediateField.adjoin E
        ({(algebraMap (Place.integralClosureAt F v) F
          (a + (algebraMap v.toValuationSubring (Place.integralClosureAt F v) d) ^ 2 * b))} :
          Set F) = ⊤ := by
  let S := Place.integralClosureAt F v
  obtain ⟨p, x, monic, lifted, generates⟩ :=
    Field.exists_integral_primitive_element_of_isFractionRing
      (R := v.toValuationSubring) (K := E) (L := F)
  have integral : IsIntegral v.toValuationSubring x := by
    refine ⟨p, monic, ?_⟩
    change Polynomial.aeval x p = 0
    rw [← Polynomial.aeval_map_algebraMap E, lifted, minpoly.aeval]
  let b (c : K) : S := kC (F := F) v c * (⟨x, integral⟩ : S)
  let z (c : K) := algebraMap S F (a + algebraMap v.toValuationSubring S d ^ 2 * b c)
  let M (c : K) := IntermediateField.adjoin E ({z c} : Set F)
  have : Finite (IntermediateField E F) :=
    Field.finite_intermediateField_of_exists_primitive_element E F ⟨x, generates⟩
  obtain ⟨c, e, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite M
  refine ⟨b c, ?_⟩
  change M c = ⊤
  have second : z e ∈ M c := eq.symm ▸ IntermediateField.mem_adjoin_simple_self E (z e)
  have both := (M c).sub_mem (IntermediateField.mem_adjoin_simple_self E (z c)) second
  let t := (d : E) ^ 2 * algebraMap K E (c - e)
  have nz : t ≠ 0 := mul_ne_zero (pow_ne_zero _ (fun h => hd (Subtype.ext h)))
    ((map_ne_zero_iff _ (algebraMap K E).injective).mpr (sub_ne_zero.mpr ne))
  have diff : z c - z e = t • x := by
    have dmap : algebraMap S F (algebraMap v.toValuationSubring S d) =
        algebraMap E F (d : E) := rfl
    have xmap : algebraMap S F (⟨x, integral⟩ : S) = x := rfl
    have scalar (y : K) : algebraMap S F (kC (F := F) v y) = algebraMap K F y := rfl
    simp only [z, b, map_add, map_mul, map_pow, dmap, xmap, scalar, t,
      Algebra.smul_def, map_sub, ← IsScalarTower.algebraMap_apply K E F]
    ring
  have le := IntermediateField.adjoin_simple_le_iff.mpr both
  rw [diff, IntermediateField.adjoin_simple_smul nz, generates] at le
  exact top_le_iff.mp le

theorem main (w : Place K F) :
    ∃ θ : F, IsIntegral (w.restrict E).toValuationSubring θ ∧
      IntermediateField.adjoin E ({θ} : Set F) = ⊤ ∧
      ∃ c : K, w.ord (θ - algebraMap K F c) = 1 ∧
        ∀ w' : Place K F, w'.restrict E = w.restrict E → w' ≠ w →
          w'.ord (θ - algebraMap K F c) = 0 := by
  let v := w.restrict E
  let S := Place.integralClosureAt F v
  let p := Place.fiberCenter F v (show w.restrict E = v from rfl)
  obtain ⟨d, hd, nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (Place.maximalIdeal_ne_bot v)
  let D := algebraMap v.toValuationSubring S d
  have nonzero : D ≠ 0 := Place.algebraMap_integralClosureAt_ne_zero (v := v) nz
  have common {u : Place K F} (hu : u.restrict E = v) :
      D ∈ (Place.fiberCenter F v hu).asIdeal := by
    have := Place.fiberCenter_liesOver hu
    exact (Ideal.mem_of_liesOver (Place.fiberCenter F v hu).asIdeal
      (maximalIdeal v.toValuationSubring) d).mp hd
  let I : Ideal S := Ideal.span {D ^ 2}
  have sq : I ≤ p.asIdeal ^ 2 :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.pow_mem_pow (common (u := w) rfl) 2)
  have strict : p.asIdeal ^ 2 < p.asIdeal ^ 1 :=
    Ideal.pow_right_strictAnti p.asIdeal p.ne_bot p.isPrime.ne_top (by decide)
  rw [pow_one] at strict
  obtain ⟨a, gen⟩ := IsDedekindDomain.exists_sup_span_eq (sq.trans strict.le)
    (show I ≠ 0 from fun e => pow_ne_zero 2 nonzero (Ideal.span_singleton_eq_bot.mp e))
  obtain ⟨b, prim⟩ := primitive_shift v a d nz
  let y := a + D ^ 2 * b
  have offset : D ^ 2 * b ∈ I := Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have force (J : Ideal S) (le : I ≤ J) (mem : y ∈ J) : p.asIdeal ≤ J := by
    have ha := J.sub_mem mem (le offset)
    rw [show y - D ^ 2 * b = a from add_sub_cancel_right ..] at ha
    exact gen.ge.trans (sup_le le ((Ideal.span_singleton_le_iff_mem _).mpr ha))
  have ha : a ∈ p.asIdeal := (Ideal.span_singleton_le_iff_mem _).mp (le_sup_right.trans gen.le)
  have hy := p.asIdeal.add_mem ha (sq.trans strict.le offset)
  have out : y ∉ p.asIdeal ^ 2 := fun h => strict.not_ge (force _ sq h)
  refine ⟨algebraMap S F y, y.property, prim, 0, ?_, ?_⟩
  · rw [map_zero, sub_zero]
    exact order_one (v := v) (w := w) rfl hy out
  · intro u hu ne
    rw [map_zero, sub_zero]
    have pos := u.ord_nonneg_of_mem (Place.forall_mem_of_restrict_eq hu y)
    refine le_antisymm (le_of_not_gt fun h => ?_) pos
    have ynz : y ≠ 0 := fun e => out (e.symm ▸ zero_mem _)
    have mem := (Place.mem_fiberCenter_iff_ord_pos hu ynz).mpr h
    let q := Place.fiberCenter F v hu
    have le : I ≤ q.asIdeal :=
      (Ideal.span_singleton_le_iff_mem _).mpr (by
        rw [pow_two]
        exact Ideal.mul_mem_left _ _ (common hu))
    have same : q = p := IsDedekindDomain.HeightOneSpectrum.ext
      (p.isMaximal.eq_of_le q.isPrime.ne_top (force _ le mem)).symm
    exact ne (Place.eq_of_fiberCenter_eq hu rfl same)

end Construction

end AlgebraicCurve.AdaptedPrimitiveProof

theorem _root_.AlgebraicCurve.Place.exists_isIntegral_adjoin_eq_top_ord_sub_algebraMap_eq_one
    {K E F : Type*} [Field K] [Field E] [Field F] [Algebra K E] [Algebra K F] [Algebra E F]
    [IsScalarTower K E F] [Infinite K] [FiniteDimensional E F] [Algebra.IsSeparable E F]
    (w : AlgebraicCurve.Place K F) :
    ∃ θ : F, IsIntegral (w.restrict E).toValuationSubring θ ∧
      IntermediateField.adjoin E ({θ} : Set F) = ⊤ ∧
      ∃ c : K, w.ord (θ - algebraMap K F c) = 1 ∧
        ∀ w' : AlgebraicCurve.Place K F, w'.restrict E = w.restrict E → w' ≠ w →
          w'.ord (θ - algebraMap K F c) = 0 :=
  AlgebraicCurve.AdaptedPrimitiveProof.main w
end
end AlgebraicCurves.Places.Proofs.Place_exists_isIntegral_adjoin_eq_top_ord_sub_algebraMap_eq_one
end ProofImplementation

open _root_.AlgebraicCurve.Place in
attribute [-instance]
  instIsPrimeCenter
  instIsFractionRingIntegralClosureAt
  instIsTorsionFreeSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
  instIsDedekindDomainIntegralClosureAt
  instFiniteSubtypeMemValuationSubringToValuationSubringIntegralClosureAt
attribute [-simp] AlgebraicCurve.Place.placeOfPrime_toValuationSubring
  AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply
  AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal
