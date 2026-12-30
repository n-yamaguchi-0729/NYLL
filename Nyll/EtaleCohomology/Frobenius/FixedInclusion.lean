/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RepresentationTheory.Coinvariants
public import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Reduction to an arithmetic fixed line of weight zero

Suppose a geometric fixed vector dies in geometric coinvariants. The
space of all such vectors is stable under the arithmetic group. Its
inclusion into the original representation is an arithmetic fixed
vector in a Hom space, and still dies in geometric coinvariants.

This allows the curve argument to use the trivial rank one subobject
inside a representation of weight zero. It does not require Frobenius
to act semisimply on the original space of geometric fixed vectors.
-/

public section

open Representation

namespace EtaleCohomology

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (S : Subgroup G)

private theorem rankOne_mem_ker (D : Submodule k V)
    (hD : ∀ g, D ≤ D.comap (ρ g)) (hfix : D ≤ (invariants (ρ.comp S.subtype)))
    (a : Module.Dual k D) (v : V) (hv : v ∈ Coinvariants.ker (ρ.comp S.subtype)) :
    a.smulRight v ∈ Coinvariants.ker ((linHom (ρ.subrepresentation D hD) ρ).comp S.subtype) := by
  let T := (linHom (ρ.subrepresentation D hD) ρ).comp S.subtype
  let f : V →ₗ[k] (D →ₗ[k] V) := LinearMap.smulRightₗ a
  have hh : Coinvariants.ker (ρ.comp S.subtype) ≤ (Coinvariants.ker T).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨s, y⟩, rfl⟩
    refine Coinvariants.mem_ker_of_eq (ρ := T) s (f y) _ ?_
    rw [map_sub]
    apply congrArg (· - f y)
    apply LinearMap.ext
    intro z
    have hz : ρ.subrepresentation D hD (s.val)⁻¹ z = z :=
      Subtype.ext (hfix z.property s⁻¹)
    change ρ s.val (a (ρ.subrepresentation D hD s.val⁻¹ z) • y) = a z • ρ s.val y
    rw [hz, map_smul]
  exact hh hv

/-- A failed injection produces a nonzero arithmetic fixed inclusion
whose class is zero in the geometric coinvariants of the Hom space. -/
theorem exists_fixed_inclusion_of_not_disjoint [S.Normal] [FiniteDimensional k V]
    (h : ¬ Disjoint (invariants (ρ.comp S.subtype)) (Coinvariants.ker (ρ.comp S.subtype))) :
    ∃ (D : Submodule k V) (hD : ∀ g, D ≤ D.comap (ρ g)),
      let T := linHom (ρ.subrepresentation D hD) ρ
      D.subtype ≠ 0 ∧ D.subtype ∈ T.invariants ∧
        D.subtype ∈ Coinvariants.ker (T.comp S.subtype) := by
  let D := (invariants (ρ.comp S.subtype)) ⊓ Coinvariants.ker (ρ.comp S.subtype)
  have hD (g : G) : D ≤ D.comap (ρ g) :=
    fun _ hx => ⟨le_comap_invariants ρ S g hx.1, Coinvariants.le_comap_ker ρ S g hx.2⟩
  refine ⟨D, hD, ?_, ?_, ?_⟩
  · intro hz
    apply h
    refine Submodule.disjoint_def.mpr fun x ha hb => ?_
    exact LinearMap.congr_fun hz (⟨x, ha, hb⟩ : D)
  · intro g
    exact LinearMap.ext fun z => ρ.self_inv_apply g z.val
  · let b := Module.finBasis k D
    have he : ∑ i, (b.coord i).smulRight (b i).val = D.subtype := by
      apply LinearMap.ext
      intro x
      have hb := congrArg D.subtype (b.sum_repr x)
      rw [map_sum] at hb
      simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, map_smul] at hb ⊢
      exact hb
    rw [← he]
    exact Submodule.sum_mem _ fun i _ => rankOne_mem_ker ρ S D hD inf_le_left
      (b.coord i) _ (b i).property.2

end EtaleCohomology
