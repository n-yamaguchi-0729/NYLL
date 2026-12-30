/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.RingTheory.Localization.Ideal
import StacksFrontier.RingTheory.Norm.BaseChangeProduct
import StacksFrontier.RingTheory.OrderOfVanishing.ResidualCokernel

/-! # The norm of a principal kernel over a discrete valuation ring -/

@[expose] public section

open scoped TensorProduct

namespace AlgebraicCurves.Valuations.Proofs
namespace Ideal_span_algebraNorm_eq_of_ker_eq_span_of_isDiscreteValuationRing.N3Alg

theorem span_norm_tmul_eq_maximalIdeal
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.Free A B] [Module.Finite A B]
    {K : Type*} [Field K] (χ : B →+* K) (hχ : Function.Surjective (χ.comp (algebraMap A B)))
    (g : B) (hg : RingHom.ker χ = Ideal.span {g})
    (𝔪 : Ideal A) (h𝔪 : RingHom.ker (χ.comp (algebraMap A B)) = 𝔪) [𝔪.IsMaximal]
    (L : Type*) [CommRing L] [Algebra A L] [IsLocalization.AtPrime L 𝔪] [IsDomain L]
    [IsDiscreteValuationRing L] :
    Ideal.span {Algebra.norm L ((1 : L) ⊗ₜ[A] g)} = IsLocalRing.maximalIdeal L := by
  classical
  let χA := χ.comp (algebraMap A B)
  let eA := (Ideal.quotientEquivAlgOfEq A h𝔪.symm).toRingEquiv.trans
    (χA.quotientKerEquivOfSurjective hχ)
  let e := eA.symm.trans (IsLocalization.AtPrime.equivQuotMaximalIdeal 𝔪 L).toRingEquiv
  have hA (a : A) : eA (Ideal.Quotient.mk 𝔪 a) = χ (algebraMap A B a) := by
    change χA.quotientKerEquivOfSurjective hχ
      (Ideal.quotientEquivAlgOfEq A h𝔪.symm (Ideal.Quotient.mk 𝔪 a)) = _
    simp only [Ideal.quotientEquivAlgOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk,
      χA, RingHom.comp_apply]
  let χₐ : B →ₐ[A] IsLocalRing.ResidueField L :=
    { e.toRingHom.comp χ with
      commutes' := fun a ↦ by
        change e (χ (algebraMap A B a)) = algebraMap A (IsLocalRing.ResidueField L) a
        rw [← hA a]
        change IsLocalization.AtPrime.equivQuotMaximalIdeal 𝔪 L
          (eA.symm (eA (Ideal.Quotient.mk 𝔪 a))) = _
        rw [RingEquiv.symm_apply_apply, IsLocalization.AtPrime.equivQuotMaximalIdeal_apply_mk]
        rfl }
  have hSurj : Function.Surjective χₐ := e.surjective.comp fun k ↦ by
    obtain ⟨a, ha⟩ := hχ k
    exact ⟨algebraMap A B a, ha⟩
  let S := 𝔪.primeCompl
  let C := L ⊗[A] B
  let : Algebra B C := Algebra.TensorProduct.rightAlgebra
  let : IsLocalization (Algebra.algebraMapSubmonoid B S) C := IsLocalization.tensorRight L S
  let : IsLocalization (Algebra.algebraMapSubmonoid (IsLocalRing.ResidueField L) S)
      (IsLocalRing.ResidueField L) := IsLocalization.of_le_isUnit (by
    rintro _ ⟨s, hs, rfl⟩
    exact (IsLocalization.map_units L (⟨s, hs⟩ : S)).map (IsLocalRing.residue L))
  let Φ := IsLocalization.mapₐ S L C (IsLocalRing.ResidueField L) χₐ
  have hΦ : Function.Surjective Φ := IsLocalization.mapₐ_surjective_of_surjective S L C
    (IsLocalRing.ResidueField L) χₐ hSurj
  let z : C := (1 : L) ⊗ₜ[A] g
  have hker : RingHom.ker Φ.toRingHom = Ideal.span {z} := by
    have hmap := Algebra.algebraMapSubmonoid_map_eq S χₐ
    have hkerχ : RingHom.ker χₐ.toRingHom = RingHom.ker χ :=
      RingHom.ker_comp_of_injective χ e.injective
    calc
      _ = (RingHom.ker χₐ.toRingHom).map (algebraMap B C) :=
        IsLocalization.ker_map (IsLocalRing.ResidueField L) χₐ.toRingHom hmap
      _ = _ := by
        rw [hkerχ, hg, Ideal.map_span, Set.image_singleton]
        rfl
  let μ : C →ₗ[L] C := Algebra.lmul L C z
  have hRange : LinearMap.ker Φ.toLinearMap = LinearMap.range μ := by
    ext x
    rw [LinearMap.mem_range]
    change x ∈ RingHom.ker Φ.toRingHom ↔ ∃ y : C, z * y = x
    rw [hker, Ideal.mem_span_singleton']
    exact exists_congr fun y ↦ by rw [mul_comm y z]
  let eCoker : (C ⧸ LinearMap.range μ) ≃ₗ[L] (Fin 1 → IsLocalRing.ResidueField L) :=
    Submodule.quotEquivOfEq _ _ hRange.symm ≪≫ₗ
      LinearMap.quotKerEquivOfSurjective Φ.toLinearMap hΦ ≪≫ₗ
      (LinearEquiv.funUnique (Fin 1) L (IsLocalRing.ResidueField L)).symm
  let b := Module.finBasis L C
  let eMatrix := (Stacks.OrderOfVanishing.quotientRangeEquivMulVecLin b b μ).symm ≪≫ₗ eCoker
  have hLen : Module.length L (L ⧸ Ideal.span {Algebra.norm L z}) = 1 := by
    rw [Algebra.norm_apply, ← LinearMap.det_toMatrix b]
    simpa only [Nat.cast_one] using Stacks.OrderOfVanishing.length_span_det_eq_of_quotientRangeEquiv
      eMatrix
  exact IsLocalRing.eq_maximalIdeal
    (Ideal.isMaximal_def.mpr (isSimpleModule_iff_isCoatom.mp (Module.length_eq_one_iff.mp hLen)))

universe u

theorem _root_.Ideal.span_algebraNorm_eq_of_ker_eq_span_of_isDiscreteValuationRing
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] [Module.Free A B] [Module.Finite A B]
    {K : Type u} [Field K] (χ : B →+* K) (hχ : Function.Surjective (χ.comp (algebraMap A B)))
    (g : B) (hg : RingHom.ker χ = Ideal.span {g})
    (𝔪 : Ideal A) (h𝔪 : RingHom.ker (χ.comp (algebraMap A B)) = 𝔪) [𝔪.IsMaximal]
    (Aₘ : Type u) [CommRing Aₘ] [Algebra A Aₘ] [IsLocalization.AtPrime Aₘ 𝔪]
    [IsDomain Aₘ] [IsDiscreteValuationRing Aₘ] :
    Ideal.span {Algebra.norm A g} = 𝔪 := by
  let I := Ideal.span {Algebra.norm A g}
  let f := algebraMap A Aₘ
  have hLocal : I.map f = 𝔪.map f := by
    change (Ideal.span {Algebra.norm A g}).map (algebraMap A Aₘ) =
      𝔪.map (algebraMap A Aₘ)
    rw [Ideal.map_span, Set.image_singleton, ← Stacks.Norm.norm_tmul_one (A := Aₘ) g,
      IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪 Aₘ]
    exact span_norm_tmul_eq_maximalIdeal χ hχ g hg 𝔪 h𝔪 Aₘ
  have hUnder : (𝔪.map f).under A = 𝔪 := by
    change (𝔪.map (algebraMap A Aₘ)).under A = 𝔪
    rw [IsLocalization.AtPrime.map_eq_maximalIdeal 𝔪 Aₘ,
      IsLocalization.AtPrime.under_maximalIdeal Aₘ 𝔪]
  have hLe : I ≤ 𝔪 := by
    calc
      I ≤ (I.map f).under A := Ideal.le_comap_map
      _ = 𝔪 := hLocal ▸ hUnder
  have hRad : I.radical = 𝔪 := by
    refine le_antisymm ((Ideal.IsMaximal.isPrime inferInstance).radical_le_iff.mpr hLe) ?_
    intro a ha
    have haKer : a ∈ RingHom.ker (χ.comp (algebraMap A B)) := h𝔪.symm ▸ ha
    have hχa : χ (algebraMap A B a) = 0 := RingHom.mem_ker.mp haKer
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (hg ▸ RingHom.mem_ker.mpr hχa)
    refine Ideal.mem_radical_iff.mpr ⟨Module.finrank A B, ?_⟩
    rw [← Algebra.norm_algebraMap, hb, map_mul]
    exact I.mul_mem_right _ (Ideal.mem_span_singleton_self _)
  have hPrim : I.IsPrimary :=
    Ideal.isPrimary_of_isMaximal_radical (hRad.symm ▸ (inferInstance : 𝔪.IsMaximal))
  have hDisj : Disjoint (𝔪.primeCompl : Set A) (I : Set A) :=
    Set.disjoint_left.mpr fun _ ha hx ↦ ha (hLe hx)
  calc
    I = (I.map f).under A :=
      (IsLocalization.under_map_of_isPrimary_disjoint 𝔪.primeCompl Aₘ hPrim hDisj).symm
    _ = 𝔪 := hLocal ▸ hUnder

end Ideal_span_algebraNorm_eq_of_ker_eq_span_of_isDiscreteValuationRing.N3Alg
end AlgebraicCurves.Valuations.Proofs
