/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Pi

/-! # A unit coordinate recognizes the graph of a relation -/

public section

namespace JannsenWingberg

/-- A one-relation submodule is a graph over its scalar coordinate when the scalar
coefficient is a unit and the first summand has zero coefficient. -/
theorem mem_graphRelation_span
    {R S J : Type*} [CommRing R] [AddCommGroup S] [Module R S] [AddCommGroup J] [Module R J]
    (u : Rˣ) (j : J) (s : S) (d : R) (z : J) :
    (s, d, z) ∈ Submodule.span R {((0, (u : R), j) : S × R × J)} ↔
      s = 0 ∧ z = d • ((↑u⁻¹ : R) • j) := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, ha⟩
    have hs : a • (0 : S) = s := congrArg Prod.fst ha
    have hd : a * (u : R) = d := congrArg (fun v : S × R × J => v.2.1) ha
    have hz : a • j = z := congrArg (fun v : S × R × J => v.2.2) ha
    refine ⟨hs.symm.trans (smul_zero a), hz.symm.trans ?_⟩
    rw [← hd, smul_smul, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  · rintro ⟨rfl, rfl⟩
    refine ⟨d * (↑u⁻¹ : R), Prod.ext (smul_zero _) (Prod.ext ?_ ?_)⟩
    · change d * (↑u⁻¹ : R) * (u : R) = d
      rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    · exact (smul_smul _ _ _).symm

/-- A linear coordinate on a rank-one summand recognizes the graph of a relation in
that summand even when the summand is presented by a different module type. -/
theorem exists_graphRelation_of_span
    {R S D J B : Type*} [CommRing R]
    [AddCommGroup S] [Module R S] [AddCommGroup D] [Module R D]
    [AddCommGroup J] [Module R J] [AddCommGroup B] [Module R B]
    (f : (S × D × J) →ₗ[R] B) (v : S × D × J)
    (hKer : LinearMap.ker f = Submodule.span R {v}) (hS : v.1 = 0)
    (e : D ≃ₗ[R] R) (u : Rˣ) (hD : e v.2.1 = (u : R)) :
    ∃ k : D →ₗ[R] J, ∀ s d z, f (s, d, z) = 0 ↔ s = 0 ∧ z = k d := by
  let k := (LinearMap.toSpanSingleton R J ((↑u⁻¹ : R) • v.2.2)).comp e.toLinearMap
  let L := (LinearEquiv.refl R S).prodCongr (e.prodCongr (LinearEquiv.refl R J))
  have hv : L v = (0, (u : R), v.2.2) := by
    change (v.1, e v.2.1, v.2.2) = _
    rw [hS, hD]
  refine ⟨k, fun s d z => ?_⟩
  rw [← LinearMap.mem_ker, hKer]
  have hEq : (s, d, z) ∈ Submodule.span R {v} ↔
      L (s, d, z) ∈ Submodule.span R {L v} := by
    simp only [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, (map_smul L a v).symm.trans (congrArg L ha)⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, L.injective ((map_smul L a v).trans ha)⟩
  rw [hEq]
  change (s, e d, z) ∈ Submodule.span R {L v} ↔ _
  rw [hv, mem_graphRelation_span]
  rfl


/-- Eliminate one unit coordinate of the original relation vector. The quotient
is the module of all remaining coordinates, with the explicit correction by
that same vector; no basis or freeness of a separately chosen quotient is assumed. -/
theorem exists_unitCoordinateQuotientEquiv
    {R ι : Type*} [CommRing R] (v : ι → R) (i : ι) (hv : IsUnit (v i)) :
    ∃ e : ((ι → R) ⧸ Submodule.span R {v}) ≃ₗ[R] ({j : ι // j ≠ i} → R),
      ∀ (x : ι → R) (j : {j : ι // j ≠ i}),
        e (Submodule.Quotient.mk x) j = x j.val - x i * (↑hv.unit⁻¹ : R) * v j.val := by
  classical
  let I := {j : ι // j ≠ i}
  let u : Rˣ := hv.unit
  have hu : v i = (u : R) := hv.unit_spec.symm
  let f : (ι → R) →ₗ[R] (I → R) :=
    (LinearMap.pi fun j : I => LinearMap.proj j.val) -
      (LinearMap.toSpanSingleton R (I → R)
        (fun j => (↑u⁻¹ : R) * v j.val)).comp
        (LinearMap.proj i : (ι → R) →ₗ[R] R)
  have hf (x : ι → R) (j : I) : f x j = x j.val - x i * (↑u⁻¹ : R) * v j.val := by
    change x j.val - x i * ((↑u⁻¹ : R) * v j.val) = _
    rw [mul_assoc]
  have hfv : f v = 0 := by
    funext j
    change f v j = 0
    rw [hf, hu, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, sub_self]
  have hKer : LinearMap.ker f = Submodule.span R {v} := by
    ext x
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hx
      refine ⟨x i * (↑u⁻¹ : R), ?_⟩
      funext j
      by_cases hj : j = i
      · subst j
        change x i * (↑u⁻¹ : R) * v i = x i
        rw [hu, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
      · have hzero : f x ⟨j, hj⟩ = 0 := congrFun hx ⟨j, hj⟩
        rw [hf] at hzero
        exact (sub_eq_zero.mp hzero).symm
    · rintro ⟨c, rfl⟩
      rw [map_smul, hfv, smul_zero]
  have hSurj : Function.Surjective f := by
    intro z
    let x : ι → R := fun j => if hj : j = i then 0 else z ⟨j, hj⟩
    have hxi : x i = 0 := dite_eq_left rfl
    refine ⟨x, ?_⟩
    funext j
    rw [hf, hxi, zero_mul, zero_mul, sub_zero]
    exact dite_eq_right j.property
  let e := (Submodule.quotEquivOfEq (Submodule.span R {v}) (LinearMap.ker f)
    hKer.symm).trans (f.quotKerEquivOfSurjective hSurj)
  refine ⟨e, ?_⟩
  intro x j
  change f.quotKerEquivOfSurjective hSurj
    (Submodule.quotEquivOfEq (Submodule.span R {v}) (LinearMap.ker f)
      hKer.symm (Submodule.Quotient.mk x)) j = _
  rw [Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]
  exact hf x j

end JannsenWingberg
