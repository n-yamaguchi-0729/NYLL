/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.FixedCoinvariants
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Testing the restricted pairing with invariant functionals

Only cup product with a class extending over the whole pencil is
needed to define an invariant functional on the middle cohomology
of the fibre. Use the map to coinvariants for the dual representation
to test these functionals on the fixed space.
-/

public section

open Representation

namespace EtaleCohomology.Lefschetz

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (ρ : Representation k G V)

/-- A functional vanishing on the fixed vectors is a sum of differences
for the contragredient representation. -/
theorem mem_dual_coinvariants_ker_iff (f : Module.Dual k V) :
    f ∈ Coinvariants.ker ρ.dual ↔ ∀ v ∈ ρ.invariants, f v = 0 := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  constructor
  · intro h v hv
    apply h (Module.Dual.eval k V v)
    have hsub : Coinvariants.ker ρ.dual ≤ LinearMap.ker (Module.Dual.eval k V v) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨g, φ⟩, rfl⟩
      change φ (ρ g⁻¹ v) - φ v = 0
      rw [(ρ.mem_invariants v).mp hv, sub_self]
    exact (Submodule.mem_dualAnnihilator _).mpr fun _ hφ => hsub hφ
  intro h F hF
  obtain ⟨v, rfl⟩ := (Module.evalEquiv k V).surjective F
  apply h v
  apply (ρ.mem_invariants v).mpr
  intro g
  apply (Module.evalEquiv k V).injective
  refine LinearMap.ext fun φ => ?_
  have he := (Submodule.mem_dualAnnihilator _).mp hF _
    (Coinvariants.sub_mem_ker g⁻¹ φ)
  change φ (ρ (g⁻¹)⁻¹ v) - φ v = 0 at he
  rw [inv_inv] at he
  exact sub_eq_zero.mp he

/-- It suffices to prove equivariance with the first argument fixed
by monodromy, and injectivity on the fixed part of the dual. -/
theorem nondegenerate_restrict_of_dual_coinvariants
    (B : LinearMap.BilinForm k V) (hB : B.SeparatingLeft)
    (hinv : ∀ x ∈ ρ.invariants, ∀ g y, B x (ρ g y) = B x y)
    (hinj : Disjoint ρ.dual.invariants (Coinvariants.ker ρ.dual)) :
    (B.restrict ρ.invariants).Nondegenerate := by
  let P := B.restrict ρ.invariants
  have hp : Function.Injective P := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have hi : B x.val ∈ ρ.dual.invariants :=
      fun g => LinearMap.ext fun y => hinv x.val x.property g⁻¹ y
    have hk : B x.val ∈ Coinvariants.ker ρ.dual :=
      (mem_dual_coinvariants_ker_iff ρ _).mpr fun y hy => LinearMap.congr_fun hx ⟨y, hy⟩
    have hz := Submodule.disjoint_def.mp hinj _ hi hk
    exact Subtype.ext (hB _ fun y => LinearMap.congr_fun hz y)
  have he : Module.finrank k ρ.invariants =
      Module.finrank k (Module.Dual k ρ.invariants) := Subspace.dual_finrank_eq.symm
  have : P.IsPerfPair := LinearMap.IsPerfPair.of_bijective P
    ⟨hp, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hp⟩
  exact this.nondegenerate

end EtaleCohomology.Lefschetz
