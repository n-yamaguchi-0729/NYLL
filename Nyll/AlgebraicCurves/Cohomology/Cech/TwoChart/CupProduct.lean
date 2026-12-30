/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech

public import Mathlib.LinearAlgebra.Prod

/-! # The cup product as a family of compatible maps between quotient presentations -/

@[expose] public noncomputable section

universe u v w z

namespace TwoChartCech.Sections

variable {R : Type u} [CommRing R] {𝒰 : Cover.{u, v} R} (S : Sections.{u, v, w} 𝒰)

theorem boundaries :
    LinearMap.range S.cechDiff = LinearMap.range S.r0 ⊔ LinearMap.range S.r1 := by
  rw [cechDiff, LinearMap.range_coprod, LinearMap.range_neg]

theorem annihilate_boundaries_iff {N : Type z} [AddCommGroup N] [Module R N]
    (t : S.M01 →ₗ[R] N) :
    LinearMap.range S.cechDiff ≤ LinearMap.ker t ↔
      (∀ m, t (S.r0 m) = 0) ∧ ∀ m, t (S.r1 m) = 0 := by
  rw [S.boundaries, sup_le_iff, LinearMap.range_le_ker_iff, LinearMap.range_le_ker_iff]
  exact and_congr (LinearMap.ext_iff) (LinearMap.ext_iff)

theorem smul_r0_mem_range_cechDiff (x : S.H0) {f : 𝒰.A01}
    (hf : f ∈ LinearMap.range 𝒰.structureSheaf.cechDiff) :
    f • S.r0 x.val.1 ∈ LinearMap.range S.cechDiff := by
  rw [𝒰.structureSheaf.boundaries, Submodule.mem_sup] at hf
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := hf
  rw [S.boundaries, add_smul]
  refine Submodule.add_mem_sup ⟨a • x.val.1, S.r0_smul _ _⟩ ⟨b • x.val.2, ?_⟩
  rw [S.r1_smul, (S.mem_H0_iff _).mp x.property, Cover.lineBundle_r1_apply, Units.val_one, one_mul]

/-- The overlap action before passing to either quotient. -/
def overlapAction : S.H0 →ₗ[R] 𝒰.A01 →ₗ[R] S.M01 where
  toFun x := (LinearMap.toSpanSingleton 𝒰.A01 S.M01 (S.r0 x.val.1)).restrictScalars R
  map_add' x y := LinearMap.ext fun a => by
    change a • S.r0 (x.val.1 + y.val.1) = a • S.r0 x.val.1 + a • S.r0 y.val.1
    rw [map_add, smul_add]
  map_smul' r x := LinearMap.ext fun a => by
    change a • S.r0 (r • x.val.1) = r • a • S.r0 x.val.1
    rw [map_smul, smul_comm]

/-- Cup product of global sections with first cohomology of the structure sheaf. -/
def cupProduct : S.H0 →ₗ[R] 𝒰.structureSheaf.H1 →ₗ[R] S.H1 :=
  let P := LinearMap.range 𝒰.structureSheaf.cechDiff
  let Q := LinearMap.range S.cechDiff
  (Submodule.mapQLinear P Q).comp
    (S.overlapAction.codRestrict (Submodule.compatibleMaps P Q)
      fun x _ hf => S.smul_r0_mem_range_cechDiff x hf)

/-- Cup product with a fixed global section. -/
abbrev cupProductFun (x : S.H0) := S.cupProduct x

@[simp] theorem cupProduct_apply_mk (x : S.H0) (f : 𝒰.A01) :
    S.cupProduct x (Submodule.Quotient.mk f) = Submodule.Quotient.mk (f • S.r0 x.val.1) := rfl

theorem cupProduct_apply_mk' (x : S.H0) (f : 𝒰.A01) :
    S.cupProduct x (Submodule.Quotient.mk f) = Submodule.Quotient.mk (f • S.r1 x.val.2) := by
  rw [cupProduct_apply_mk, (S.mem_H0_iff _).mp x.property]

/-- Any linear target admits the trace construction. -/
def descendTrace {N : Type z} [AddCommGroup N] [Module R N]
    (t : S.M01 →ₗ[R] N) (ht : LinearMap.range S.cechDiff ≤ LinearMap.ker t) : S.H1 →ₗ[R] N :=
  (LinearMap.range S.cechDiff).liftQ t ht

/-- Descend a functional vanishing on coboundaries to first cohomology. -/
abbrev traceForm (t : S.M01 →ₗ[R] R) (ht : LinearMap.range S.cechDiff ≤ LinearMap.ker t) :=
  S.descendTrace t ht

@[simp] theorem traceForm_mk (t : S.M01 →ₗ[R] R) (ht : LinearMap.range S.cechDiff ≤ LinearMap.ker t)
    (m : S.M01) : S.traceForm t ht (Submodule.Quotient.mk m) = t m := rfl

/-- Compose the cup product with the descended trace form. -/
def tracePairing (t : S.M01 →ₗ[R] R) (ht : LinearMap.range S.cechDiff ≤ LinearMap.ker t) :
    S.H0 →ₗ[R] 𝒰.structureSheaf.H1 →ₗ[R] R :=
  (LinearMap.llcomp R _ _ _ (S.descendTrace t ht)).comp S.cupProduct

@[simp] theorem tracePairing_apply_mk (t : S.M01 →ₗ[R] R) (ht : LinearMap.range S.cechDiff ≤
  LinearMap.ker t)
    (x : S.H0) (f : 𝒰.A01) :
    S.tracePairing t ht x (Submodule.Quotient.mk f) = t (f • S.r0 x.val.1) := rfl

end TwoChartCech.Sections
