/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The obstruction to extending a class across the boundary

The image of restriction is the annihilator of the compact-support
boundary. On the quotient by that image the operator on ordinary
cohomology is killed by the characteristic polynomial on the twisted
dual of the boundary. Only the boundary operator needs an inverse.
-/

public section

open Polynomial

namespace EtaleCohomology.Lefschetz

variable {K U V A B C : Type*} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]

/-- A polynomial in two adjoint operators is again an adjoint pair. -/
theorem pairing_aeval (Q : A →ₗ[K] B →ₗ[K] C) (F : Module.End K A) (G : Module.End K B)
    (h : ∀ x y, Q (F x) y = Q x (G y)) (p : K[X]) (x : A) (y : B) :
    Q (aeval F p x) y = Q x (aeval G p y) := by
  induction p using Polynomial.induction_on generalizing x y with
  | C a => simp only [aeval_C, Module.algebraMap_end_apply, map_smul, LinearMap.smul_apply]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a ih =>
    conv_lhs => rw [pow_succ', mul_left_comm]
    conv_rhs => rw [pow_succ, ← mul_assoc]
    rw [map_mul (aeval F), map_mul (aeval G), aeval_X, aeval_X,
      mul_apply_eq_comp, mul_apply_eq_comp, h, ih]

/-- Restriction is adjoint to extension by zero. Exactness on the
compact-support side identifies the image on the ordinary side. -/
theorem mem_range_iff_annihilates_boundary
    (P : U →ₗ[K] V →ₗ[K] K) (Q : A →ₗ[K] C →ₗ[K] K) [P.IsPerfPair] [Q.IsPerfPair]
    (r : U →ₗ[K] A) (δ : B →ₗ[K] C) (e : C →ₗ[K] V)
    (he : Function.Exact δ e) (hr : ∀ u c, Q (r u) c = P u (e c)) (x : A) :
    x ∈ LinearMap.range r ↔ ∀ b, Q x (δ b) = 0 := by
  constructor
  · rintro ⟨u, rfl⟩ b
    rw [hr, he.apply_apply_eq_zero, map_zero]
  · intro hx
    have hm : Q x ∈ LinearMap.range e.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, he.linearMap_ker_eq,
        Submodule.mem_dualAnnihilator]
      rintro _ ⟨b, rfl⟩
      exact hx b
    obtain ⟨v, hv⟩ := hm
    obtain ⟨u, rfl⟩ := (LinearMap.IsPerfPair.bijective_left P).surjective v
    refine ⟨u, (LinearMap.IsPerfPair.bijective_left Q).injective ?_⟩
    exact (LinearMap.ext fun c => hr u c).trans hv

/-- Twisted inverse on ordinary cohomology, adjoint to the Frobenius
acting on compactly supported cohomology. -/
@[expose] noncomputable def twistedInverse (c : K) (F : A ≃ₗ[K] A) : Module.End K A :=
  c • F.symm.toLinearMap

private theorem aeval_dual_charpoly_apply [FiniteDimensional K V] (F : Module.End K V) (x : V) :
    aeval F F.dualMap.charpoly x = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  have he := pairing_aeval (Module.Dual.eval K V) F F.dualMap (fun _ _ => rfl)
    F.dualMap.charpoly x f
  rw [F.dualMap.aeval_self_charpoly, LinearMap.zero_apply, map_zero] at he
  exact he

/-- The characteristic polynomial of the twisted dual of the boundary
sends every class to the image of the ambient space. The target of the
test need not be a field or even finite dimensional. This allows a test
at all prime-power levels, with values in a localized product. -/
theorem boundary_charpoly_image [FiniteDimensional K B]
    (Q : A →ₗ[K] B →ₗ[K] C) (r : U →ₗ[K] A)
    (hi : ∀ x, x ∈ LinearMap.range r ↔ ∀ b, Q x b = 0)
    (F : Module.End K A) (G : B ≃ₗ[K] B) (c : K)
    (h : ∀ x b, Q (F x) (G b) = c • Q x b) :
    (∀ x ∈ LinearMap.range r, F x ∈ LinearMap.range r) ∧
    (∀ x, aeval F (twistedInverse c G).dualMap.charpoly x ∈ LinearMap.range r) := by
  have ha (x b) : Q (F x) b = Q x (twistedInverse c G b) := by
    rw [twistedInverse, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, map_smul, ← h,
      LinearEquiv.apply_symm_apply]
  constructor
  · intro x hx
    exact (hi _).mpr fun b => (ha x b).trans ((hi x).mp hx _)
  · intro x
    refine (hi _).mpr fun b => ?_
    rw [pairing_aeval Q F (twistedInverse c G) ha, aeval_dual_charpoly_apply, map_zero]

end EtaleCohomology.Lefschetz
