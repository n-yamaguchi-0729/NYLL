/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.MiddleDegree
public import Nyll.EtaleCohomology.Frobenius.CoinvariantSplitting
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A criterion using just the constant part of the local system

Under a perfect invariant pairing, the radical of its restriction to
the fixed space is exactly the kernel of the canonical map from fixed
vectors to coinvariants. It suffices to prove injectivity for this one
subspace. No claim about semisimplicity of a Frobenius operator is needed.
-/

public section

open Representation

namespace EtaleCohomology.Lefschetz

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V)

/-- A vector is a sum of monodromy differences if and only if it
annihilates the entire fixed space. -/
theorem mem_coinvariants_ker_iff (B : LinearMap.BilinForm k V) [B.IsPerfPair]
    (hinv : ∀ g x y, B (ρ g x) (ρ g y) = B x y) (x : V) :
    x ∈ Coinvariants.ker ρ ↔ ∀ y ∈ ρ.invariants, B x y = 0 := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  constructor
  · intro h y hy
    apply h (B.flip y)
    rw [Submodule.mem_dualAnnihilator]
    have hsub : Coinvariants.ker ρ ≤ LinearMap.ker (B.flip y) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨g, v⟩, rfl⟩
      have he := hinv g v y
      rw [(ρ.mem_invariants y).mp hy g] at he
      change B (ρ g v - v) y = 0
      rw [map_sub, LinearMap.sub_apply, he, sub_self]
    exact fun v hv => hsub hv
  intro h φ hφ
  obtain ⟨y, rfl⟩ := (LinearMap.IsPerfPair.bijective_right B).surjective φ
  apply h y
  apply (ρ.mem_invariants y).mpr
  intro g
  apply (LinearMap.IsPerfPair.bijective_right B).injective
  refine LinearMap.ext fun v => ?_
  obtain ⟨u, rfl⟩ := (Function.RightInverse.surjective (ρ.self_inv_apply g)) v
  have he := (Submodule.mem_dualAnnihilator _).mp hφ _ (Coinvariants.sub_mem_ker g u)
  rw [map_sub, sub_eq_zero] at he
  exact (hinv g u y).trans he.symm

/-- Injectivity on the fixed space of the map to coinvariants gives the
nondegenerate pairing required in the middle degree. -/
theorem nondegenerate_restrict_of_coinvariants (B : LinearMap.BilinForm k V) [B.IsPerfPair]
    (hinv : ∀ g x y, B (ρ g x) (ρ g y) = B x y)
    (hinj : Disjoint ρ.invariants (Coinvariants.ker ρ)) :
    (B.restrict ρ.invariants).Nondegenerate := by
  have left (P : LinearMap.BilinForm k V) [P.IsPerfPair]
      (hp : ∀ g x y, P (ρ g x) (ρ g y) = P x y) :
      (P.restrict ρ.invariants).SeparatingLeft := by
    intro x hx
    apply Subtype.ext
    exact (Submodule.disjoint_def.mp hinj x.val x.property)
      ((mem_coinvariants_ker_iff ρ P hp x).mpr fun y hy => hx ⟨y, hy⟩)
  have : B.flip.IsPerfPair := ‹B.IsPerfPair›.flip
  exact ⟨left B hinv, left B.flip (fun g x y => hinv g y x)⟩

end EtaleCohomology.Lefschetz
