/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.Tactic.Ring
public import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.Basic
import Mathlib.Algebra.Field.ULift
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.TensorProduct.Maps
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.SmoothCharacteristicZero
import StacksFrontier.RingTheory.RegularLocalRing.AssociatedGradedPolynomial
import Nyll.SchemeTheory.GroupSchemes.HopfAlgebra.Subalgebras
import StacksFrontier.RingTheory.RegularRing.Defs
import StacksFrontier.RingTheory.Smooth.RegularRing

/-!
# Local domains in characteristic-zero Hopf algebras

Cartier's smoothness theorem gives regular local domains at the primes of a finite-type Hopf
algebra over a characteristic-zero field. The augmentation filtration and cotangent-space
lemmas describe the local structure at the identity.
-/

@[expose] public section

/-- A rational point of a Noetherian algebra has finite-dimensional conormal space. -/
theorem Ideal.finite_cotangent_of_point {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [IsNoetherianRing A] (x : A →ₐ[K] K) :
    Module.Finite K (RingHom.ker x.toRingHom).Cotangent := by
  let I := RingHom.ker x.toRingHom
  have : Module.Finite K (A ⧸ I) := by
    apply Module.Finite.of_surjective (Algebra.linearMap K (A ⧸ I))
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨x a, Ideal.Quotient.eq.mpr ?_⟩
    change x (algebraMap K A (x a) - a) = 0
    rw [map_sub, x.commutes, Algebra.algebraMap_self_apply, sub_self]
  have : Module.Finite (A ⧸ I) I.Cotangent := Module.Finite.of_restrictScalars_finite A _ _
  have : IsScalarTower K (A ⧸ I) I.Cotangent := IsScalarTower.to₁₃₄ K A (A ⧸ I) I.Cotangent
  exact Module.Finite.trans (A ⧸ I) I.Cotangent

theorem HopfAlgebra.exists_fin_lift_basis_ker_counitAlgHom_sq_of_finiteType
    (K : Type*) [Field K]
    (A : Type*) [CommRing A] [HopfAlgebra K A] [Algebra.FiniteType K A] :
    ∃ (n : ℕ) (ξ : Fin n → A),
      (∀ i, ξ i ∈ RingHom.ker (Bialgebra.counitAlgHom K A).toRingHom) ∧
      LinearIndependent K
        (fun i ↦ Ideal.Quotient.mk
          ((RingHom.ker (Bialgebra.counitAlgHom K A).toRingHom) ^ 2) (ξ i)) ∧
      (∀ a ∈ RingHom.ker (Bialgebra.counitAlgHom K A).toRingHom,
        ∃ c : Fin n → K,
          a - ∑ i, c i • ξ i ∈ (RingHom.ker (Bialgebra.counitAlgHom K A).toRingHom) ^ 2) := by
  classical
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let I := RingHom.ker (Bialgebra.counitAlgHom K A).toRingHom
  have : Module.Finite K I.Cotangent :=
    Ideal.finite_cotangent_of_point (Bialgebra.counitAlgHom K A)
  let b := Module.finBasis K I.Cotangent
  let j := I.cotangentToQuotientSquare.restrictScalars K
  choose v lift using fun i => I.toCotangent_surjective (b i)
  have repr (i) : j (b i) = Ideal.Quotient.mk (I ^ 2) (v i).val := by
    rw [← lift i]
    rfl
  refine ⟨Module.finrank K I.Cotangent, fun i => (v i).val, fun i => (v i).property, ?_, ?_⟩
  · have inj : Function.Injective j := I.cotangentToQuotientSquare_injective
    rw [← funext repr]
    exact b.linearIndependent.map' j (LinearMap.ker_eq_bot.mpr inj)
  · intro a ha
    let w := I.toCotangent ⟨a, ha⟩
    refine ⟨fun i => b.repr w i, Ideal.Quotient.eq.mp ?_⟩
    have expansion := congrArg j (b.sum_repr w)
    rw [map_sum] at expansion
    change j w = Ideal.Quotient.mkₐ K (I ^ 2) (∑ i, b.repr w i • (v i).val)
    rw [map_sum]
    simp only [map_smul, repr] at expansion ⊢
    exact expansion.symm

namespace HopfAlgebra

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

universe u v

private theorem regular_of_finiteType_of_charZero
    (K : Type u) [Field K] [CharZero K]
    (A : Type v) [CommRing A] [HopfAlgebra K A] [Algebra.FiniteType K A] : IsRegularRing A := by
  let L := ULift.{v} K
  let B := L ⊗[K] A
  let : CharZero L := (ULift.ringEquiv : L ≃+* K).toRingHom.charZero
  let f := Spec (CommRingCat.of B) ↘ Spec (CommRingCat.of L)
  have hSmooth : Smooth f :=
    @smooth_of_groupScheme_of_charZero L _ _ _ f
      (instGrpObjSpecAsOverSpec (R := CommRingCat.of L) (A := CommRingCat.of B)) inferInstance
  have : Algebra.Smooth L B := by
    rw [← RingHom.smooth_algebraMap, ← CommRingCat.hom_ofHom (algebraMap L B),
      ← HasRingHomProperty.Spec_iff (P := @Smooth)]
    exact hSmooth
  have : IsRegularRing B := Algebra.isRegularRing_of_smooth L B
  let e : B ≃ₐ[K] A :=
    (Algebra.TensorProduct.congr (ULift.algEquiv : L ≃ₐ[K] K)
      AlgEquiv.refl).trans (Algebra.TensorProduct.lid K A)
  exact IsRegularRing.of_ringEquiv e.toRingEquiv

private theorem isDomain_atPrime_of_finiteType_of_charZero
    (K : Type u) [Field K] [CharZero K]
    (A : Type v) [CommRing A] [HopfAlgebra K A] [Algebra.FiniteType K A]
    (p : Ideal A) [p.IsPrime] : IsDomain (Localization.AtPrime p) := by
  have : IsRegularRing A := regular_of_finiteType_of_charZero K A
  have : IsRegularLocalRing (Localization.AtPrime p) :=
    IsRegularRing.isRegularLocalRing_of_isLocalization p (Localization.AtPrime p)
  exact IsRegularLocalRing.isDomain (Localization.AtPrime p)

/-- The localization of a characteristic-zero finite-type Hopf algebra at its augmentation
ideal is a domain. -/
theorem isDomain_localization_atPrime_ker_counitAlgHom_of_finiteType_of_charZero
    (K : Type u) [Field K] [CharZero K]
    (A : Type v) [CommRing A] [HopfAlgebra K A] [Algebra.FiniteType K A] :
    have : (RingHom.ker (Bialgebra.counitAlgHom K A).toRingHom).IsPrime :=
      RingHom.ker_isPrime (Bialgebra.counitAlgHom K A).toRingHom
    IsDomain (Localization.AtPrime (RingHom.ker (Bialgebra.counitAlgHom K A).toRingHom)) := by
  intro hp
  exact isDomain_atPrime_of_finiteType_of_charZero K A _

/-- The localization at a rational point of a characteristic-zero finite-type Hopf algebra
is a domain. -/
theorem isDomain_localization_atPrime_ker_algHom_of_finiteType_of_charZero
    (K : Type u) [Field K] [CharZero K]
    (A : Type v) [CommRing A] [HopfAlgebra K A] [Algebra.FiniteType K A]
    (χ : A →ₐ[K] K) :
    have : (RingHom.ker χ.toRingHom).IsPrime := RingHom.ker_isPrime χ.toRingHom
    IsDomain (Localization.AtPrime (RingHom.ker χ.toRingHom)) := by
  intro hp
  exact isDomain_atPrime_of_finiteType_of_charZero K A _

open AssociatedGraded IsLocalRing

private theorem initial_eq_zero {R : Type*} [CommRing R] (I : Ideal R) (d : ℕ)
    (a : ↥(I ^ d)) : classOfPow I d a = 0 ↔ a.val ∈ I ^ (d + 1) := by
  classical
  change DirectSum.of (fun j => piece (M := R) I j) d
    (AssociatedGraded.mk I d ⟨a.val, by simpa only [ring_power_eq] using a.property⟩) = 0 ↔ _
  rw [map_eq_zero_iff _ (DirectSum.of_injective d), AssociatedGraded.mk,
    Submodule.Quotient.mk_eq_zero]
  simp only [Submodule.mem_comap, Submodule.coe_subtype, ring_power_eq]

private theorem regular_order {R : Type*} [CommRing R] [IsRegularLocalRing R]
    {m n : ℕ} {x y : R}
    (hx : x ∈ maximalIdeal R ^ m) (hx' : x ∉ maximalIdeal R ^ (m + 1))
    (hy : y ∈ maximalIdeal R ^ n) (hy' : y ∉ maximalIdeal R ^ (n + 1)) :
    x * y ∉ maximalIdeal R ^ (m + n + 1) := by
  classical
  let I := maximalIdeal R
  obtain ⟨s, hcard, hgen⟩ := (IsNoetherian.noetherian I).exists_span_finset_card_eq_spanFinrank
  have hs : Ideal.ofList s.toList = I := by
    rw [Ideal.ofList, ← hgen]
    congr 1
    ext a
    simp only [Set.mem_ofPred_eq, Finset.mem_toList, Finset.mem_coe]
  have hmem (i : Fin s.toList.length) : s.toList[i] ∈ I := by
    rw [← hs]
    exact Ideal.subset_span (List.getElem_mem i.isLt)
  let e := (IsRegularLocalRing.gradedRingEquivMvPolynomial s.toList hs
    (by rw [Finset.length_toList]; exact hcard) hmem).symm
  intro hxy
  have h := classOfPow_mul I m n ⟨x, hx⟩ ⟨y, hy⟩
  have hz := (initial_eq_zero I (m + n) ⟨x * y, by
    rw [pow_add]
    exact Ideal.mul_mem_mul hx hy⟩).mpr hxy
  have hprod := congrArg e (h.symm.trans hz)
  rw [map_mul, map_zero, mul_eq_zero] at hprod
  rcases hprod with h₁ | h₂
  · exact hx' ((initial_eq_zero I m ⟨x, hx⟩).mp (e.injective (h₁.trans (map_zero e).symm)))
  · exact hy' ((initial_eq_zero I n ⟨y, hy⟩).mp (e.injective (h₂.trans (map_zero e).symm)))

private theorem point_order {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [IsRegularRing A] (χ : A →ₐ[K] K) {m n : ℕ} {x y : A}
    (hx : x ∈ RingHom.ker χ.toRingHom ^ m) (hx' : x ∉ RingHom.ker χ.toRingHom ^ (m + 1))
    (hy : y ∈ RingHom.ker χ.toRingHom ^ n) (hy' : y ∉ RingHom.ker χ.toRingHom ^ (n + 1)) :
    x * y ∉ RingHom.ker χ.toRingHom ^ (m + n + 1) := by
  let I := RingHom.ker χ.toRingHom
  have : I.IsPrime := RingHom.ker_isPrime χ.toRingHom
  let R := Localization.AtPrime I
  have : IsRegularLocalRing R := IsRegularRing.isRegularLocalRing_of_isLocalization I R
  let f := algebraMap A R
  have forward {z : A} {d : ℕ} (h : z ∈ I ^ d) : f z ∈ maximalIdeal R ^ d := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal I R, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem f h
  have reflect {z : A} {d : ℕ} (h : z ∈ I ^ d) (hn : z ∉ I ^ (d + 1)) :
      f z ∉ maximalIdeal R ^ (d + 1) := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal I R, ← Ideal.map_pow]
    intro hz
    obtain ⟨a, ha, haz⟩ :=
      (IsLocalization.algebraMap_mem_map_algebraMap_iff I.primeCompl R _ z).mp hz
    have hu : χ a ≠ 0 := ha
    have hdiff : a - algebraMap K A (χ a) ∈ I := by
      change χ (a - algebraMap K A (χ a)) = 0
      rw [map_sub, χ.commutes, Algebra.algebraMap_self_apply, sub_self]
    have hc : algebraMap K A (χ a) * z ∈ I ^ (d + 1) := by
      have hmul := Ideal.mul_mem_mul hdiff h
      rw [← pow_succ', sub_mul] at hmul
      simpa only [sub_sub_cancel] using (I ^ (d + 1)).sub_mem haz hmul
    apply hn
    simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu, map_one, one_mul] using
      (I ^ (d + 1)).mul_mem_left (algebraMap K A (χ a)⁻¹) hc
  intro h
  exact regular_order (forward hx) (reflect hx hx') (forward hy) (reflect hy hy')
    (by rw [← map_mul]; exact forward h)

/-- Membership in an ideal power is witnessed inside every subalgebra containing
a suitable finite set of coefficients and factors. -/
private theorem support_pow (k : Type*) [Field k] {A : Type*} [CommRing A] [Algebra k A]
    (I : Ideal A) {d : ℕ} {z : A} (hz : z ∈ I ^ d) :
    ∃ s : Finset A, ∀ B : Subalgebra k A, (↑s : Set A) ⊆ B →
      ∃ b : B, b.val = z ∧ b ∈ I.comap B.val.toRingHom ^ d := by
  classical
  induction d generalizing z with
  | zero =>
    refine ⟨{z}, fun B h => ⟨⟨z, h (Finset.mem_singleton_self z)⟩, rfl, ?_⟩⟩
    rw [pow_zero, Ideal.one_eq_top]
    exact Submodule.mem_top
  | succ d ih =>
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro x hx y hy
      obtain ⟨s, hs⟩ := ih hx
      refine ⟨insert y s, fun B h => ?_⟩
      obtain ⟨b, hb, hmem⟩ := hs B (fun _ ha => h (Finset.mem_insert_of_mem ha))
      let c : B := ⟨y, h (Finset.mem_insert_self y s)⟩
      refine ⟨b * c, congrArg (· * y) hb, ?_⟩
      rw [pow_succ]
      exact Ideal.mul_mem_mul hmem (show c ∈ I.comap B.val.toRingHom from hy)
    · rintro _ _ ⟨s, hs⟩ ⟨t, ht⟩
      refine ⟨s ∪ t, fun B h => ?_⟩
      rw [Finset.coe_union, Set.union_subset_iff] at h
      obtain ⟨a, ha, h₁⟩ := hs B h.1
      obtain ⟨b, hb, h₂⟩ := ht B h.2
      exact ⟨a + b, congrArg₂ (· + ·) ha hb, Ideal.add_mem _ h₁ h₂⟩

private theorem mul_not_mem_next_pow
    (K : Type*) [Field K] [CharZero K] (A : Type*) [CommRing A] [HopfAlgebra K A]
    {m n : ℕ} {x y : A}
    (hx : x ∈ RingHom.ker (Bialgebra.counitAlgHom K A).toRingHom ^ m)
    (hx' : x ∉ RingHom.ker (Bialgebra.counitAlgHom K A).toRingHom ^ (m + 1))
    (hy : y ∈ RingHom.ker (Bialgebra.counitAlgHom K A).toRingHom ^ n)
    (hy' : y ∉ RingHom.ker (Bialgebra.counitAlgHom K A).toRingHom ^ (n + 1)) :
    x * y ∉ RingHom.ker (Bialgebra.counitAlgHom K A).toRingHom ^ (m + n + 1) := by
  classical
  intro hxy
  let ε := Bialgebra.counitAlgHom K A
  let I := RingHom.ker ε.toRingHom
  obtain ⟨s, hs⟩ := support_pow K I hx
  obtain ⟨t, ht⟩ := support_pow K I hy
  obtain ⟨u, hu⟩ := support_pow K I hxy
  have full (z : A ⊗[K] A) :
      z ∈ Submodule.span K {w : A ⊗[K] A | ∃ a ∈ (⊤ : Subalgebra K A),
        ∃ b ∈ (⊤ : Subalgebra K A), w = a ⊗ₜ[K] b} := by
    induction z using TensorProduct.inductionOn with
    | tmul a b => exact Submodule.subset_span ⟨a, trivial, b, trivial, rfl⟩
    | add _ _ ha hb => exact Submodule.add_mem _ ha hb
  obtain ⟨B, _, hfg, hB, hΔ, hS⟩ :=
    exists_fg_subalgebra_comul_mem_antipode_mem_of_finset_subset (⊤ : Subalgebra K A)
      (fun _ _ => full _) (fun _ _ => trivial) (s ∪ t ∪ u) (fun _ _ => trivial)
  rw [Finset.coe_union, Finset.coe_union, Set.union_subset_iff, Set.union_subset_iff] at hB
  obtain ⟨a, ha, h₁⟩ := hs B hB.1.1
  obtain ⟨b, hb, h₂⟩ := ht B hB.1.2
  obtain ⟨c, hc, h₃⟩ := hu B hB.2
  have hab : a * b = c := Subtype.ext ((congrArg₂ (· * ·) ha hb).trans hc.symm)
  let _ := B.hopfAlgebraOfComulMem
    (fun z hz => (SchemeTheory.HopfSubalgebras.FiniteGeneration.tensorRange_iff B _).mpr
      (hΔ z hz)) hS
  have : Algebra.FiniteType K B := (Subalgebra.fg_iff_finiteType B).mp hfg
  have : IsRegularRing B := regular_of_finiteType_of_charZero K B
  have transport {d : ℕ} {z : B} (h : z ∈ I.comap B.val.toRingHom ^ d) : z.val ∈ I ^ d := by
    have h' := Ideal.mem_map_of_mem B.val.toRingHom h
    rw [Ideal.map_pow] at h'
    have le : (I.comap B.val.toRingHom).map B.val.toRingHom ≤ I := Ideal.map_comap_le
    exact Ideal.pow_right_mono le d h'
  apply point_order (ε.comp B.val) (x := a) (y := b) (m := m) (n := n) h₁ ?_ h₂ ?_
  · rw [hab]
    exact h₃
  · exact fun h => hx' (ha ▸ transport h)
  · exact fun h => hy' (hb ▸ transport h)

theorem mul_not_mem_ker_counitAlgHom_pow_succ_of_lift_basis_charZero
    (K : Type*) [Field K] [CharZero K]
    (A : Type*) [CommRing A] [HopfAlgebra K A]
    {ι : Type*} [Fintype ι] {ξ : ι → A}
    (_hξI : ∀ i, ξ i ∈ RingHom.ker (Bialgebra.counitAlgHom K A).toRingHom)
    (_hξli : LinearIndependent K
      (fun i ↦ Ideal.Quotient.mk ((RingHom.ker (Bialgebra.counitAlgHom K A).toRingHom) ^ 2) (ξ i)))
    (_hξspan : ∀ a ∈ RingHom.ker (Bialgebra.counitAlgHom K A).toRingHom,
      ∃ c : ι → K, a - ∑ i, c i • ξ i ∈ (RingHom.ker (Bialgebra.counitAlgHom K A).toRingHom) ^ 2)
    {m n : ℕ} {x y : A}
    (hxm : x ∈ (RingHom.ker (Bialgebra.counitAlgHom K A).toRingHom) ^ m)
    (hxm' : x ∉ (RingHom.ker (Bialgebra.counitAlgHom K A).toRingHom) ^ (m + 1))
    (hyn : y ∈ (RingHom.ker (Bialgebra.counitAlgHom K A).toRingHom) ^ n)
    (hyn' : y ∉ (RingHom.ker (Bialgebra.counitAlgHom K A).toRingHom) ^ (n + 1)) :
    x * y ∉ (RingHom.ker (Bialgebra.counitAlgHom K A).toRingHom) ^ (m + n + 1) :=
  mul_not_mem_next_pow K A hxm hxm' hyn hyn'

end HopfAlgebra
