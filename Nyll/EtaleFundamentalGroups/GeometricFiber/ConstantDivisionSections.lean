/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticDivisionFactor

/-!
# Constant sections on the two geometric fibres

Evaluation identifies the labels bijectively with geometric points over
the specified structure map. The argument uses only the orthogonal
idempotents of a product, so that no residue characteristic is excluded.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace GoodReductionJacobian.RelativeGroupLaw

universe u

variable (R T : Type u) [CommRing R] [Field T] [Algebra R T] {C : Type u}

local notation "P" => Multiplicative C

/-- A constant geometric section determines its original label. -/
theorem constantDivisionSection_injective :
    Function.Injective (constantDivisionSection R T (C := C)) := by
  classical
  intro c d h
  unfold constantDivisionSection Spec.algebraMap at h
  rw [← Spec.map_comp, ← Spec.map_comp] at h
  have hp := Spec.map_injective h
  let a := Multiplicative.ofAdd c
  let b := Multiplicative.ofAdd d
  have hab : a = b := by
    by_contra hn
    let δ : P → R := Pi.single a 1
    have he := RingHom.congr_fun (congrArg CommRingCat.Hom.hom hp) δ
    change algebraMap R T (δ a) = algebraMap R T (δ b) at he
    have ha : δ a = 1 := by simp only [δ, Pi.single_eq_same]
    have hb : δ b = 0 := by simp only [δ, Pi.single_eq_of_ne (Ne.symm hn)]
    rw [ha, hb, map_one, map_zero] at he
    exact one_ne_zero he
  exact congrArg Multiplicative.toAdd hab

/-- Every geometric point of the constant finite scheme above the
specified coefficient map comes from one of the labels. -/
theorem exists_constantDivisionSection [Finite C]
    (x : Spec (.of T) ⟶ Spec (.of (P → R)))
    (hx : x ≫ Spec.algebraMap R (P → R) = Spec.algebraMap R T) :
    ∃ c : C, x = constantDivisionSection R T c := by
  classical
  let : Fintype P := Fintype.ofFinite P
  obtain ⟨φ, rfl⟩ := Spec.map_surjective x
  unfold Spec.algebraMap at hx
  rw [← Spec.map_comp] at hx
  have ha (r : R) : φ.hom (algebraMap R (P → R) r) = algebraMap R T r :=
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hx)) r
  have nz : ∑ i : P, φ.hom (Pi.single i (1 : R)) ≠ 0 := by
    rw [← map_sum, Finset.univ_sum_single (fun _ : P => (1 : R))]
    change φ.hom 1 ≠ 0
    rw [map_one]
    exact one_ne_zero
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  refine ⟨i.toAdd, ?_⟩
  unfold constantDivisionSection Spec.algebraMap
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro y
  change φ.hom y = algebraMap R T (y i)
  rw [← ha]
  apply mul_right_cancel₀ hi
  rw [← map_mul, ← map_mul]
  apply congrArg φ.hom
  funext j
  by_cases hji : j = i
  · subst j
    rfl
  · rw [Pi.mul_apply, Pi.mul_apply, Pi.single_eq_of_ne hji, mul_zero, mul_zero]

end GoodReductionJacobian.RelativeGroupLaw
