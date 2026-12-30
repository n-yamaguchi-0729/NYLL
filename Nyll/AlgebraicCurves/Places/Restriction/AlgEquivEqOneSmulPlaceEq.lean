/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Divisors.Maps.Semilinear
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Places.Orders.MemRangeAlgebraMapOrdEqZeroAlgClosed
public import Nyll.AlgebraicCurves.Differentials.Kaehler.TranscendentalSeparable


/-!
# Faithfulness of the action on places

Every nonzero element is an eigenvector. The additive map σ − id commutes
with σ, so a function and its translate by one must have the same eigenvalue
whenever their common image under σ − id is nonzero.
-/

public section

namespace AlgebraicCurves.Places.Proofs.AlgEquiv_eq_one_of_forall_smul_place_eq

universe u v

open AlgebraicCurve IntermediateField

namespace QForm1

variable {K : Type u} {F : Type v} [Field K] [Field F] [Algebra K F]

theorem ord_map_eq (σ : F ≃ₐ[K] F) (h : ∀ v : Place K F, σ • v = v) (v : Place K F) (f : F) :
    v.ord (σ f) = v.ord f := by
  exact (congrArg (fun w : Place K F => w.ord (σ f)) (h v).symm).trans (Place.ord_smul σ v f)

variable [IsAlgClosed K]

theorem exists_map_eq_algebraMap_mul (j : F) (hj : Transcendental K j) [FiniteDimensional K⟮j⟯ F]
    (σ : F ≃ₐ[K] F) (h : ∀ v : Place K F, σ • v = v) {f : F} (hf : f ≠ 0) :
    ∃ c : K, σ f = algebraMap K F c * f := by
  have ratio : σ f / f ∈ (algebraMap K F).range := by
    apply Place.mem_range_algebraMap_of_forall_ord_eq_zero_of_isAlgClosed j hj
    intro v
    rw [div_eq_mul_inv, v.ord_mul ((map_ne_zero σ).mpr hf) (inv_ne_zero hf), v.ord_inv,
      ord_map_eq σ h v, add_neg_cancel]
  obtain ⟨a, ha⟩ := RingHom.mem_range.mp ratio
  exact ⟨a, ((eq_div_iff hf).mp ha).symm⟩

theorem algEquiv_eq_one_of_forall_smul_place_eq (j : F) (hj : Transcendental K j)
    [FiniteDimensional K⟮j⟯ F]
    (σ : F ≃ₐ[K] F) (h : ∀ v : Place K F, σ • v = v) : σ = 1 := by
  have scaled (x : F) : ∃ a : K, σ x = algebraMap K F a * x := by
    rcases eq_or_ne x 0 with rfl | nx
    · exact ⟨0, by rw [map_zero, mul_zero]⟩
    exact exists_map_eq_algebraMap_mul j hj σ h nx
  have difference {x : F} {a : K} (e : σ x = algebraMap K F a * x) :
      σ (σ x - x) = algebraMap K F a * (σ x - x) := by
    rw [map_sub, mul_sub]
    exact congrArg₂ (· - ·) ((congrArg σ e).trans (by rw [map_mul, σ.commutes])) e
  apply AlgEquiv.ext
  intro x
  change σ x = x
  by_contra moved
  obtain ⟨a, ha⟩ := scaled x
  obtain ⟨b, hb⟩ := scaled (x + 1)
  have shift := difference hb
  rw [map_add σ, map_one σ, add_sub_add_right_eq_sub] at shift
  have eq := mul_right_cancel₀ (sub_ne_zero.mpr moved) ((difference ha).symm.trans shift)
  rw [map_add, map_one, ha, eq, mul_add, mul_one] at hb
  exact moved (ha.trans (by rw [eq, ← add_left_cancel hb, one_mul]))

theorem algebra_transcendental_of_nontrivial_kaehler [Nontrivial (Ω[F⁄K])] :
    Algebra.Transcendental K F := by
  apply Algebra.transcendental_iff_not_isAlgebraic.mpr
  intro algebraic
  let : Algebra.IsIntegral K F := Algebra.isAlgebraic_iff_isIntegral.mp algebraic
  have onto : Function.Surjective (algebraMap K F) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral.surjective
  let : Algebra.FormallyUnramified K F :=
    Algebra.FormallyUnramified.of_surjective (Algebra.ofId K F) onto
  exact false_of_nontrivial_of_subsingleton (Ω[F⁄K])

end QForm1

open QForm1 in
theorem _root_.AlgebraicCurve.AlgEquiv.eq_one_of_forall_smul_place_eq
    {K : Type u} {F : Type v} [Field K] [IsAlgClosed K] [Field F] [Algebra K F] [IsCurveOver K F]
    [Algebra.EssFiniteType K F]
    (σ : F ≃ₐ[K] F) (h : ∀ v : Place K F, σ • v = v) : σ = 1 := by
  let : Algebra.Transcendental K F := algebra_transcendental_of_nontrivial_kaehler
  obtain ⟨j, hj, finite, _⟩ :=
    exists_transcendental_isSeparable_of_finrank_kaehlerDifferential_eq_one
    (IsCurveOver.finrank_kaehler (K := K) (F := F))
  exact algEquiv_eq_one_of_forall_smul_place_eq j hj σ h

end AlgebraicCurves.Places.Proofs.AlgEquiv_eq_one_of_forall_smul_place_eq
