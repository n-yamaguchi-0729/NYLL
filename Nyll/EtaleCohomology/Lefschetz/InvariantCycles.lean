/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RingTheory.Coprime.Basic

/-!
# Recovering invariant cycles from the open pencil

For the restriction `r : Hᵐ(X) → Hᵐ(Y)`, removing the axis gives a further restriction
`j : Hᵐ(Y) → Hᵐ(Y°)`. On that open fibre, invariant classes lift along the restriction
`s : Hᵐ(X°) → Hᵐ(Y°)`. Coprime Frobenius polynomials separate these classes from the
boundary contribution. The last step restores classes supported on the axis.
-/

public section

namespace EtaleCohomology.Lefschetz

open Polynomial

variable {K U V A T G : Type*} [Field K] [Group G]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup A] [Module K A] [AddCommGroup T] [Module K T]

/-- Suppose `p` kills the images of invariant classes and `q` kills the images of
open lifts modulo classes from `U`. If these polynomials are coprime, every invariant
class comes from `U` as soon as classes supported on the axis do. -/
theorem range_eq_invariants_of_coprime
    (r : U →ₗ[K] V) (j : V →ₗ[K] T) (s : A →ₗ[K] T)
    (ρ : Representation K G V) (F : Module.End K T) (p q : K[X]) (hpq : IsCoprime p q)
    (hres : LinearMap.range r ≤ ρ.invariants)
    (hlift : ∀ v ∈ ρ.invariants, j v ∈ LinearMap.range s)
    (hstable : LinearMap.range (j.comp r) ≤ (LinearMap.range (j.comp r)).comap F)
    (hp : ∀ v ∈ ρ.invariants, aeval F p (j v) = 0)
    (hq : ∀ x, aeval F q (s x) ∈ LinearMap.range (j.comp r))
    (haxis : LinearMap.ker j ≤ LinearMap.range r) :
    LinearMap.range r = ρ.invariants := by
  refine le_antisymm hres ?_
  intro v hv
  have hopen : aeval F q (j v) ∈ LinearMap.range (j.comp r) := by
    obtain ⟨x, hx⟩ := hlift v hv
    rw [← hx]
    exact hq x
  obtain ⟨a, b, hab⟩ := hpq
  have hbezout : j v = aeval F b (aeval F q (j v)) := by
    simpa [hp v hv] using congrArg (fun t : K[X] => aeval F t (j v)) hab.symm
  rw [← Submodule.comap_map_eq_self haxis, Submodule.mem_comap, ← LinearMap.range_comp, hbezout]
  exact aeval_apply_smul_mem_of_le_comap hopen b F hstable

end EtaleCohomology.Lefschetz
