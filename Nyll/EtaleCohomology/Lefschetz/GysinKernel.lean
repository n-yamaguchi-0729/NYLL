/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Exactness of a Gysin map from orthogonality of complementary supports

In a bidegree in which Gysin is adjoint to restriction to the closed
part, the image is the annihilator of the restriction kernel. This gives
a criterion for exactness at the middle term of localization without a
separate construction of cohomology with support.
-/

public section

namespace EtaleCohomology.Lefschetz

variable {K U V W Z T : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]
    [AddCommGroup T] [Module K T]

/-- Under perfect pairings the Gysin image is exactly the annihilator
of the closed restriction kernel. -/
theorem mem_range_gysin_iff (r : U →ₗ[K] V) (g : Z →ₗ[K] W)
    (P : W →ₗ[K] U →ₗ[K] K) [P.IsPerfPair]
    (Q : Z →ₗ[K] V →ₗ[K] K) [Q.IsPerfPair]
    (hadj : ∀ y x, P (g y) x = Q y (r x)) (w : W) :
    w ∈ LinearMap.range g ↔ ∀ x, r x = 0 → P w x = 0 := by
  constructor
  · rintro ⟨z, rfl⟩ x hx
    rw [hadj, hx, map_zero]
  intro h
  have hp : P w ∈ LinearMap.range r.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact h
  obtain ⟨f, hf⟩ := hp
  obtain ⟨z, rfl⟩ := (LinearMap.IsPerfPair.bijective_left Q).surjective f
  refine ⟨z, (LinearMap.IsPerfPair.bijective_left P).injective ?_⟩
  exact (LinearMap.ext (hadj z) : P (g z) = r.dualMap (Q z)).trans hf

/-- The orthogonality of classes vanishing on complementary pieces gives
one direction of exactness. Only the vanishing of the composite remains. -/
theorem exact_gysin_of_disjoint_support (r : U →ₗ[K] V) (g : Z →ₗ[K] W) (v : W →ₗ[K] T)
    (P : W →ₗ[K] U →ₗ[K] K) [P.IsPerfPair]
    (Q : Z →ₗ[K] V →ₗ[K] K) [Q.IsPerfPair]
    (hadj : ∀ y x, P (g y) x = Q y (r x))
    (hdisj : ∀ w x, v w = 0 → r x = 0 → P w x = 0) (hzero : ∀ y, v (g y) = 0) :
    Function.Exact g v := by
  intro w
  constructor
  · exact fun hw => (mem_range_gysin_iff r g P Q hadj w).mpr fun x hx => hdisj w x hw hx
  · rintro ⟨y, rfl⟩
    exact hzero y

end EtaleCohomology.Lefschetz
