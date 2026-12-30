/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.DedekindDomain.PID
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.TensorProduct.Finite
import StacksFrontier.RingTheory.DiscreteValuationRing.Unramified

/-! # A finite locally principal overring over a discrete valuation ring -/

@[expose] public section

open IsLocalRing
open scoped TensorProduct

/-- There is a finite overring containing the integral closure that is locally principal at
maximal ideals. -/
theorem IsDiscreteValuationRing.exists_finite_locallyPrincipalOverring
    {C : Type*} [CommRing C] [IsDomain C] [IsDiscreteValuationRing C]
    (K₀ : Type*) [Field K₀] [Algebra C K₀] [IsFractionRing C K₀]
    {κ : Type*} [Field κ] [Algebra K₀ κ] [Algebra C κ] [IsScalarTower C K₀ κ] [FiniteDimensional K₀
      κ]
    [Algebra.IsSeparable K₀ κ]
    {A : Type*} [CommRing A] [Algebra C A] [Algebra A κ] [IsScalarTower C A κ] :
    ∃ D₁ : Subalgebra A κ, Module.Finite A D₁ ∧ (∀ x : κ, IsIntegral C x → x ∈ D₁) ∧
      ∀ 𝔫 : Ideal D₁, 𝔫.IsMaximal → ∃ t ∈ 𝔫, ∀ x ∈ 𝔫, ∃ s ∉ 𝔫, ∃ y : D₁, s * x = t * y := by
  let B := integralClosure C κ
  have hNorm := integralClosure_finite_dedekind_and_degree_eq_sum_ramification_inertia C K₀ κ
  let : Module.Finite C B := hNorm.1
  let : IsDedekindDomain B := hNorm.2.2.2.1
  let : IsFractionRing B κ := integralClosure.isFractionRing_of_finite_extension K₀ κ
  have hPrimes : {P : Ideal B | P.IsPrime}.Finite := by
    obtain ⟨n, m, _, hmax, -⟩ := hNorm.2.2.2.2
    refine ((Set.finite_singleton (⊥ : Ideal B)).union (Set.finite_range m)).subset ?_
    intro q hq
    by_cases hq0 : q = ⊥
    · exact Or.inl hq0
    · exact Or.inr ((hmax q).mp (hq.isMaximal hq0)).exists
  let : IsPrincipalIdealRing B := IsPrincipalIdealRing.of_finite_primes hPrimes
  let f : A ⊗[C] B →ₐ[A] κ :=
    Algebra.TensorProduct.lift (Algebra.ofId A κ) B.val (fun _ _ ↦ Commute.all _ _)
  let D := f.range
  have hBD (b : B) : (b : κ) ∈ D := by
    refine ⟨(1 : A) ⊗ₜ[C] b, ?_⟩
    change f ((1 : A) ⊗ₜ[C] b) = (b : κ)
    simp only [f, Algebra.TensorProduct.lift_tmul, map_one, one_mul, Subalgebra.val_apply]
  let : Algebra B D := ((algebraMap B κ).codRestrict D hBD).toAlgebra
  let M := (IsUnit.submonoid D).comap (algebraMap B D).toMonoidHom
  have hinj : Function.Injective (algebraMap B D) := fun _ _ h ↦
    (IsFractionRing.injective B κ) (congrArg (fun d : D ↦ (d : κ)) h)
  have : IsLocalization M D := by
    refine (isLocalization_iff M D).mpr ⟨fun b ↦ b.property, ?_, ?_⟩
    · intro x
      obtain ⟨a, b, hab, hfrac⟩ := IsFractionRing.exists_reduced_fraction B (x : κ)
      have hx : x * algebraMap B D b = algebraMap B D a := Subtype.ext
        (IsLocalization.eq_mk'_iff_mul_eq.mp hfrac.symm)
      have hb : IsUnit (algebraMap B D b) := by
        apply isUnit_of_dvd_one
        obtain ⟨u, v, huv⟩ := hab.isCoprime
        refine ⟨algebraMap B D u * x + algebraMap B D v, ?_⟩
        calc
          1 = algebraMap B D u * algebraMap B D a + algebraMap B D v * algebraMap B D b := by
            rw [← map_mul, ← map_mul, ← map_add, huv, map_one]
          _ = _ := by rw [← hx]; ring
      exact ⟨⟨a, ⟨b, hb⟩⟩, hx⟩
    · intro x y h
      exact ⟨1, by rw [hinj h]⟩
  refine ⟨D, Module.Finite.range f.toLinearMap, fun x hx ↦ hBD ⟨x, hx⟩, ?_⟩
  intro n hn
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (n.under B)).principal
  let t := algebraMap B D g
  have ht : n = Ideal.span {t} := by
    change n = Ideal.span {algebraMap B D g}
    rw [← IsLocalization.map_under M D n, hg, Ideal.map_span, Set.image_singleton]
  refine ⟨t, ht.symm ▸ Ideal.mem_span_singleton_self t, fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp (ht ▸ hx)
  exact ⟨1, hn.isPrime.one_notMem, y, by rw [one_mul, hy]⟩
