/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.Tactic.Ring
public import Nyll.SchemeTheory.RingTheory.Dilatation.Basic

import StacksFrontier.AlgebraicGeometry.AffineBlowupLift.Ring

/-!
# Affine dilatations and changes of coefficients

Adding the denominator to the centre leaves the chart unchanged. Thus Stacks'
universal property applies even when the centre does not contain the denominator.
Clearing one denominator describes the kernel of any chart map. The same
criterion controls both quotient maps and localizations.
-/

@[expose] public section

namespace AffineDilatation

open AbelianVarieties.NOSProofs.AffineDilatationRegularity.AffineDilatation

universe u v

open scoped nonZeroDivisors
open Stacks.AlgebraicGeometry

section

variable {A : Type*} [CommRing A] (I : Ideal A) (a : A)

theorem subalgebra_sup_span :
    subalgebra (I ⊔ Ideal.span {a}) a = subalgebra I a := by
  apply le_antisymm
  · rw [subalgebra_eq_adjoin]
    apply Algebra.adjoin_le
    intro z hz
    obtain ⟨x, hx, rfl⟩ := (mem_gen_iff _ a z).mp hz
    obtain ⟨y, hy, t, ht, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ht
    let L := Localization.Away a
    let w : L := divElem I a y hy
    have hw : w * algebraMap A L a = algebraMap A L y :=
      IsLocalization.mk'_spec L y (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a)
    have repr : w + algebraMap A L c =
        IsLocalization.mk' L (y + a * c) (⟨a, Submonoid.mem_powers a⟩ : Submonoid.powers a) := by
      apply IsLocalization.eq_mk'_iff_mul_eq.mpr
      change (w + algebraMap A L c) * algebraMap A L a = _
      rw [add_mul, hw, map_add, map_mul, mul_comm (algebraMap A L c)]
    rw [← repr]
    exact (subalgebra I a).add_mem (divElem I a y hy).property ((subalgebra I a).algebraMap_mem c)
  · rw [subalgebra_eq_adjoin]
    apply Algebra.adjoin_le
    intro z hz
    obtain ⟨x, hx, rfl⟩ := (mem_gen_iff I a z).mp hz
    exact (divElem (I ⊔ Ideal.span {a}) a x (Ideal.mem_sup_left hx)).property

/-- A common denominator description, with no assumption on the centre. -/
theorem exists_numerator (x : Ring I a) :
    ∃ (n : ℕ) (r : A), r ∈ (I ⊔ Ideal.span {a}) ^ n ∧
      a ^ n • x = algebraMap A (Ring I a) r := by
  have mem : a ∈ I ⊔ Ideal.span {a} := Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)
  have hx : (x : Localization.Away a) ∈ subalgebra I a := x.property
  have hx' := (congrArg (fun S : Subalgebra A (Localization.Away a) =>
    (x : Localization.Away a) ∈ S) (subalgebra_sup_span I a)).mpr hx
  obtain ⟨n, r, hr, eq⟩ := (mem_subalgebra_iff_exists_mem_pow _ a mem _).mp hx'
  refine ⟨n, r, hr, Subtype.ext ?_⟩
  change a ^ n • (x : Localization.Away a) = algebraMap A (Localization.Away a) r
  rw [← eq, Algebra.smul_def, mul_comm]
  exact IsLocalization.mk'_spec (Localization.Away a) r (⟨a ^ n, n, rfl⟩ : Submonoid.powers a)

theorem numerator_lift {n : ℕ} {r : A} (hr : r ∈ (I ⊔ Ideal.span {a}) ^ n) :
    ∃ x : Ring I a, a ^ n • x = algebraMap A (Ring I a) r := by
  let z := IsLocalization.mk' (Localization.Away a) r
    (⟨a ^ n, n, rfl⟩ : Submonoid.powers a)
  have hz : z ∈ subalgebra I a := by
    rw [← subalgebra_sup_span I a]
    apply (mem_subalgebra_iff_exists_mem_pow _ a
      (Ideal.mem_sup_right (Ideal.mem_span_singleton_self a)) _).mpr
    exact ⟨n, r, hr, rfl⟩
  refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
  change a ^ n • z = algebraMap A (Localization.Away a) r
  rw [Algebra.smul_def, mul_comm]
  exact IsLocalization.mk'_spec (Localization.Away a) r (⟨a ^ n, n, rfl⟩ : Submonoid.powers a)

theorem subsingleton_of_regular {C : Type*} [CommRing C] [Algebra A C]
    (hreg : IsSMulRegular C a) : Subsingleton (Ring I a →ₐ[A] C) := by
  have nz : algebraMap A C a ∈ nonZeroDivisors C := by
    apply mem_nonZeroDivisors_iff_left.mpr
    intro c hc
    apply hreg
    change a • c = a • (0 : C)
    rw [smul_zero, Algebra.smul_def]
    exact hc
  exact ⟨fun f g => AffineBlowupLift.ext nz f g⟩

end

theorem nonempty_algHom_and_subsingleton_of_isSMulRegular
    {A : Type u} [CommRing A] (I : Ideal A) (a : A)
    {C : Type v} [CommRing C] [Algebra A C] (hreg : IsSMulRegular C a)
    (hI : I.map (algebraMap A C) ≤ Ideal.span {algebraMap A C a}) :
    Nonempty (AffineDilatation.Ring I a →ₐ[A] C) ∧
      Subsingleton (AffineDilatation.Ring I a →ₐ[A] C) := by
  refine ⟨?_, subsingleton_of_regular I a hreg⟩
  have principal : (I ⊔ Ideal.span {a}).map (algebraMap A C) = Ideal.span {algebraMap A C a} := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, sup_eq_right.mpr hI]
  have nz : algebraMap A C a ∈ nonZeroDivisors C := by
    apply mem_nonZeroDivisors_iff_left.mpr
    intro c hc
    apply hreg
    change a • c = a • (0 : C)
    rw [smul_zero, Algebra.smul_def]
    exact hc
  have enlarged : Nonempty (Ring (I ⊔ Ideal.span {a}) a →ₐ[A] C) :=
    ⟨AffineBlowupLift.lift nz principal⟩
  unfold Ring at enlarged ⊢
  rwa [subalgebra_sup_span] at enlarged

section

variable {A : Type*} [CommRing A] (I : Ideal A) (a : A)
    (B : Type*) [CommRing B] [Algebra A B]

local notation "f" => algebraMap A B
local notation "D" => Ring I a
local notation "E" => Ring (I.map (algebraMap A B)) (algebraMap A B a)

theorem regular_target : IsSMulRegular E a := by
  have reg :=
    AbelianVarieties.NOSProofs.AffineDilatationRegularity.AffineDilatation.BasicProps.isSMulRegular
      (I.map f) (f a)
  intro x y h
  apply reg
  change f a • x = f a • y
  rwa [algebraMap_smul, algebraMap_smul]

theorem nonempty_chart_map : Nonempty (D →ₐ[A] E) := by
  refine (nonempty_algHom_and_subsingleton_of_isSMulRegular I a (regular_target I a B) ?_).1
  rw [IsScalarTower.algebraMap_eq A B E, ← Ideal.map_map, RingHom.comp_apply]
  apply Ideal.map_le_iff_le_comap.mpr
  intro y hy
  rw [Ideal.mem_comap]
  exact Ideal.mem_span_singleton.mpr
    ⟨divElem _ _ y hy, (algebraMap_mul_divElem (I.map f) (f a) y hy).symm⟩

/-- All chart maps have kernel the saturation of the coefficient kernel. -/
theorem chart_map_eq_zero_iff (φ : D →ₐ[A] E) (x : D) :
    φ x = 0 ↔ ∃ n : ℕ, a ^ n • x ∈ (RingHom.ker f).map (algebraMap A D) := by
  constructor
  · intro hx
    obtain ⟨n, r, _, hr⟩ := exists_numerator I a x
    have zero : algebraMap B (Localization.Away (f a)) (f r) = 0 := by
      have h := congrArg φ hr
      rw [map_smul, hx, smul_zero, φ.commutes, IsScalarTower.algebraMap_apply A B E] at h
      exact congrArg Subtype.val h.symm
    obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (f a)) (Localization.Away (f a))
        (f r)).mp zero
    have ker : a ^ k * r ∈ RingHom.ker f := by
      rw [RingHom.mem_ker, map_mul, map_pow]
      exact hk
    refine ⟨k + n, ?_⟩
    rw [pow_add, mul_smul, hr, Algebra.smul_def, ← map_mul]
    exact Ideal.mem_map_of_mem _ ker
  · rintro ⟨n, hn⟩
    have le : (RingHom.ker f).map (algebraMap A D) ≤ RingHom.ker φ.toRingHom := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      change φ (algebraMap A D r) = 0
      rw [φ.commutes, IsScalarTower.algebraMap_apply A B E,
        RingHom.mem_ker.mp hr, map_zero]
    have zero := RingHom.mem_ker.mp (le hn)
    apply IsSMulRegular.pow n (regular_target I a B)
    change a ^ n • φ x = a ^ n • (0 : E)
    rw [← map_smul, smul_zero]
    exact zero

theorem chart_map_surjective (φ : D →ₐ[A] E) (hf : Function.Surjective f) :
    Function.Surjective φ := by
  intro y
  obtain ⟨n, b, hb, eq⟩ := exists_numerator (I.map f) (f a) y
  rw [← Set.image_singleton («f» := f), ← Ideal.map_span, ← Ideal.map_sup, ← Ideal.map_pow] at hb
  obtain ⟨r, hr, rfl⟩ := (Ideal.mem_map_iff_of_surjective f hf).mp hb
  obtain ⟨x, hx⟩ := numerator_lift I a hr
  refine ⟨x, ?_⟩
  apply IsSMulRegular.pow n (regular_target I a B)
  change a ^ n • φ x = a ^ n • y
  rw [← map_smul, hx, φ.commutes, IsScalarTower.algebraMap_apply A B E, ← eq, ← map_pow,
    algebraMap_smul]

end

theorem exists_algHom_surjective_ker_iff_of_surjective
    {R : Type u} [CommRing R] (π : R)
    {C A : Type u} [CommRing C] [CommRing A] [Algebra R C] [Algebra R A] [Algebra C A]
        [IsScalarTower R C A]
    (hsurj : Function.Surjective (algebraMap C A)) (J : Ideal C) :
    ∃ θ' : AffineDilatation.Ring J (algebraMap R C π) →ₐ[C]
        AffineDilatation.Ring (J.map (algebraMap C A)) (algebraMap R A π),
      Function.Surjective θ' ∧
      ∀ x : AffineDilatation.Ring J (algebraMap R C π),
        θ' x = 0 ↔ ∃ ν : ℕ, (algebraMap R _ π) ^ ν * x ∈
          (RingHom.ker (algebraMap C A)).map (algebraMap C (AffineDilatation.Ring J (algebraMap R C
              π))) := by
  rw [IsScalarTower.algebraMap_apply R C A π]
  obtain ⟨φ⟩ := nonempty_chart_map J (algebraMap R C π) A
  refine ⟨φ, chart_map_surjective J _ A φ hsurj, fun x => ?_⟩
  rw [chart_map_eq_zero_iff J _ A φ]
  simp only [Algebra.smul_def, map_pow, ← IsScalarTower.algebraMap_apply R C]

section

variable {A : Type u} [CommRing A] (I : Ideal A) (a : A)
    (M : Submonoid A) (B : Type v) [CommRing B] [Algebra A B] [IsLocalization M B]

local notation "f" => algebraMap A B
local notation "D" => Ring I a
local notation "E" => Ring (I.map (algebraMap A B)) (algebraMap A B a)

theorem chart_map_isLocalization (φ : D →ₐ[A] E) :
    @IsLocalization _ _ (Algebra.algebraMapSubmonoid D M) E _ φ.toRingHom.toAlgebra := by
  let : Algebra D E := φ.toRingHom.toAlgebra
  refine (isLocalization_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · rintro ⟨_, m, hm, rfl⟩
    change IsUnit (φ (algebraMap A D m))
    rw [φ.commutes, IsScalarTower.algebraMap_apply A B E]
    exact (IsLocalization.map_units B (⟨m, hm⟩ : M)).map (algebraMap B E)
  · intro y
    obtain ⟨n, b, hb, eq⟩ := exists_numerator (I.map f) (f a) y
    rw [← Set.image_singleton («f» := f), ← Ideal.map_span, ← Ideal.map_sup, ← Ideal.map_pow] at hb
    obtain ⟨⟨⟨r, hr⟩, m⟩, hm⟩ := (IsLocalization.mem_map_algebraMap_iff M B).mp hb
    obtain ⟨x, hx⟩ := numerator_lift I a hr
    refine ⟨⟨x, ⟨algebraMap A D m, m, m.property, rfl⟩⟩, ?_⟩
    change y * φ (algebraMap A D m) = φ x
    apply IsSMulRegular.pow n (regular_target I a B)
    change a ^ n • (y * φ (algebraMap A D m)) = a ^ n • φ x
    have clear : a ^ n • y = algebraMap B E b := by
      rw [← algebraMap_smul B, map_pow, eq]
    rw [← smul_mul_assoc, clear, ← map_smul, hx, φ.commutes, φ.commutes,
      IsScalarTower.algebraMap_apply A B E, IsScalarTower.algebraMap_apply A B E,
      ← map_mul]
    exact congrArg (algebraMap B E) hm
  · intro x y h
    have diff : φ (x - y) = 0 := by rw [map_sub, sub_eq_zero]; exact h
    obtain ⟨n, hn⟩ := (chart_map_eq_zero_iff I a B φ _).mp diff
    let L := Localization (Algebra.algebraMapSubmonoid D M)
    have le : (RingHom.ker f).map (algebraMap A D) ≤ RingHom.ker (algebraMap D L) := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro r hr
      obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff M B r).mp (RingHom.mem_ker.mp hr)
      rw [Ideal.mem_comap]
      apply RingHom.mem_ker.mpr
      apply (IsLocalization.map_eq_zero_iff (Algebra.algebraMapSubmonoid D M) L _).mpr
      exact ⟨⟨algebraMap A D m, m, m.property, rfl⟩, by rw [← map_mul, hm, map_zero]⟩
    obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff (Algebra.algebraMapSubmonoid D M) L _).mp
      (RingHom.mem_ker.mp (le hn))
    refine ⟨c, ?_⟩
    apply sub_eq_zero.mp
    rw [← mul_sub]
    apply IsSMulRegular.pow n
      (BasicProps.isSMulRegular I a)
    change a ^ n • ((c : D) * (x - y)) = a ^ n • (0 : D)
    rw [smul_zero, ← mul_smul_comm]
    exact hc

end

theorem exists_algHom_isLocalization_map
    {A : Type u} [CommRing A] (I : Ideal A) (a : A) (_ha : a ∈ I)
    (M : Submonoid A) (A' : Type v) [CommRing A'] [Algebra A A'] [IsLocalization M A'] :
    ∃ φ : AffineDilatation.Ring I a →ₐ[A]
        AffineDilatation.Ring (I.map (algebraMap A A')) (algebraMap A A' a),
      @IsLocalization _ _ (Algebra.algebraMapSubmonoid (AffineDilatation.Ring I a) M)
        (AffineDilatation.Ring (I.map (algebraMap A A')) (algebraMap A A' a)) _
        φ.toRingHom.toAlgebra := by
  obtain ⟨φ⟩ := nonempty_chart_map I a A'
  exact ⟨φ, chart_map_isLocalization I a M A' φ⟩

end AffineDilatation
