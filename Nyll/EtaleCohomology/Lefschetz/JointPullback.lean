/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.CharpolyRootsExact

/-!
# Characteristic roots detected by a finite family of restrictions

A geometric eigenvector has a nonzero restriction to at least one of
the summands. This uses flatness twice in the application, first to
invert the prime and then to pass to the complex numbers.
-/

public section

open Stacks.EtaleCohomology

namespace EtaleCohomology.Lefschetz

variable {ι V : Type*} [Finite ι] {W : ι → Type*}
    [AddCommGroup V] [∀ i, AddCommGroup (W i)]

/-- A finite jointly injective family stays jointly injective under flat
base change. The coefficient modules may have torsion. -/
theorem injective_pi_baseChange {R : Type*} [CommRing R] (S : Type*) [CommRing S]
    [Algebra R S] [Module.Flat R S] [Module R V] [∀ i, Module R (W i)]
    (f : ∀ i, V →ₗ[R] W i) (h : Function.Injective (LinearMap.pi f)) :
    Function.Injective (LinearMap.pi (fun i => (f i).baseChange S)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let e := TensorProduct.piRight R S S W
  have hv : Function.Injective ((LinearMap.pi f).baseChange S) := by
    rw [LinearMap.baseChange_eq_lTensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap (LinearMap.pi f) h
  have he : LinearMap.pi (fun i => (f i).baseChange S) =
      e.toLinearMap.comp ((LinearMap.pi f).baseChange S) := by
    refine LinearMap.ext fun x => ?_
    induction x using TensorProduct.inductionOn with
    | tmul q a => rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  rw [he]
  exact e.injective.comp hv

/-- A root of the original characteristic polynomial is seen on a piece. -/
theorem exists_isRoot_of_injective_pi {K L : Type*} [Field K] [Field L]
    [Module K V] [∀ i, Module K (W i)] [FiniteDimensional K V]
    [∀ i, FiniteDimensional K (W i)]
    (σ : K →+* L) (F : Module.End K V) (G : ∀ i, Module.End K (W i))
    (f : ∀ i, V →ₗ[K] W i) (h : Function.Injective (LinearMap.pi f))
    (he : ∀ i x, f i (F x) = G i (f i x)) {z : L}
    (hz : (F.charpoly.map σ).IsRoot z) : ∃ i, ((G i).charpoly.map σ).IsRoot z := by
  let := σ.toAlgebra
  rw [isRoot_charpoly_map_iff_hasEigenvalue_baseChange] at hz
  obtain ⟨x, hx⟩ := hz.exists_hasEigenvector
  have hn : ∃ i, (f i).baseChange L x ≠ 0 := by
    by_contra! hc
    apply hx.2
    apply injective_pi_baseChange L f h
    rw [map_zero]
    exact funext hc
  obtain ⟨i, hi⟩ := hn
  have hcomm : (f i).baseChange L ∘ₗ F.baseChange L =
      (G i).baseChange L ∘ₗ (f i).baseChange L := by
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,
      show f i ∘ₗ F = G i ∘ₗ f i from LinearMap.ext (he i)]
  refine ⟨i, (isRoot_charpoly_map_iff_hasEigenvalue_baseChange σ _ _).mpr
    (Module.End.hasEigenvalue_of_hasEigenvector (x := (f i).baseChange L x) ⟨?_, hi⟩)⟩
  rw [Module.End.mem_eigenspace_iff]
  exact (LinearMap.congr_fun hcomm.symm x).trans
    ((congrArg ((f i).baseChange L) hx.apply_eq_smul).trans (map_smul _ _ _))

end EtaleCohomology.Lefschetz
