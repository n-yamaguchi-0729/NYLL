/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleCohomology.Lefschetz.FixedFunctionals
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Splitting an inclusion by testing fixed vectors on two Hom spaces

The dual test on endomorphisms supplies invariant representatives
of their coinvariant classes. The direct test on maps into the ambient
space then detects whether such a class becomes zero. No equivariant
splitting is needed to establish either test.
-/

public section

open Representation

namespace EtaleCohomology.Lefschetz

variable {k H V W : Type*} [Field k] [Group H] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρ : Representation k H V)

/-- In a semisimple representation a stable complement of the space of
differences consists of fixed vectors. Hence invariant functionals that
vanish on fixed vectors vanish everywhere. -/
theorem disjoint_dual_coinvariants_of_semisimple [FiniteDimensional k V]
    (hs : IsSemisimpleRepresentation ρ) :
    Disjoint ρ.dual.invariants (Coinvariants.ker ρ.dual) := by
  let K : Subrepresentation ρ :=
    { toSubmodule := Coinvariants.ker ρ
      apply_mem_toSubmodule := fun g x hx =>
        (Coinvariants.mk_eq_zero ρ).mp
          ((Coinvariants.mk_self_apply ρ g x).trans ((Coinvariants.mk_eq_zero ρ).mpr hx)) }
  obtain ⟨D, hD⟩ := exists_isCompl K
  have htop : K.toSubmodule ⊔ D.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hD.sup_eq_top
  have hi : K.toSubmodule ⊓ D.toSubmodule = ⊥ :=
    congrArg Subrepresentation.toSubmodule hD.inf_eq_bot
  have hd : D.toSubmodule ≤ ρ.invariants := by
    intro v hv g
    apply sub_eq_zero.mp
    apply (Submodule.mem_bot (R := k)).mp
    rw [← hi]
    exact ⟨Coinvariants.sub_mem_ker g v,
      D.toSubmodule.sub_mem (D.apply_mem_toSubmodule g hv) hv⟩
  refine Submodule.disjoint_def.mpr fun f hf hk => LinearMap.ext fun v => ?_
  have hK : Coinvariants.ker ρ ≤ LinearMap.ker f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, x⟩, rfl⟩
    have hx := LinearMap.congr_fun (hf g⁻¹) x
    change f (ρ (g⁻¹)⁻¹ x) = f x at hx
    rw [inv_inv] at hx
    change f (ρ g x - x) = 0
    rw [map_sub, hx, sub_self]
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp
    (show v ∈ K.toSubmodule ⊔ D.toSubmodule by rw [htop]; exact Submodule.mem_top)
  have hx' : f x = 0 := hK hx
  rw [map_add, hx', zero_add]
  exact (mem_dual_coinvariants_ker_iff ρ f).mp hk y (hd hy)

/-- A functional on coinvariants is determined by its values on fixed
vectors as soon as invariant functionals inject into their coinvariants. -/
theorem surjective_fixed_coinvariants_of_dual [FiniteDimensional k V]
    (hd : Disjoint ρ.dual.invariants (Coinvariants.ker ρ.dual)) :
    Function.Surjective ((Coinvariants.mk ρ).domRestrict ρ.invariants) := by
  apply LinearMap.dualMap_injective_iff.mp
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  let l := f.comp (Coinvariants.mk ρ)
  have hl : l ∈ ρ.dual.invariants := by
    intro g
    refine LinearMap.ext fun v => ?_
    change f (Coinvariants.mk ρ (ρ g⁻¹ v)) = f (Coinvariants.mk ρ v)
    rw [Coinvariants.mk_self_apply]
  have hk : l ∈ Coinvariants.ker ρ.dual :=
    (mem_dual_coinvariants_ker_iff ρ l).mpr fun v hv => LinearMap.congr_fun hf ⟨v, hv⟩
  have hzero := Submodule.disjoint_def.mp hd l hl hk
  refine LinearMap.ext fun x => ?_
  obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective ρ x
  exact LinearMap.congr_fun hzero v

/-- Detect injectivity on coinvariants by lifting an arbitrary source class to
a fixed vector and testing its image in the target. -/
theorem injective_coinvariants_of_fixed_tests [FiniteDimensional k V]
    (σ : Representation k H W) (i : IntertwiningMap ρ σ) (hi : Function.Injective i)
    (hd : Disjoint ρ.dual.invariants (Coinvariants.ker ρ.dual))
    (ht : Disjoint σ.invariants (Coinvariants.ker σ)) :
    Function.Injective (Coinvariants.map ρ σ i) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨v, rfl⟩ := surjective_fixed_coinvariants_of_dual ρ hd x
  change Coinvariants.map ρ σ i (Coinvariants.mk ρ v.val) = 0 at hx
  rw [Coinvariants.map_mk, Coinvariants.mk_eq_zero] at hx
  have hv : i v.val ∈ σ.invariants := by
    intro g
    rw [← IntertwiningMap.isIntertwining ρ σ i g v.val, v.property g]
  have hzero : v.val = 0 := hi ((Submodule.disjoint_def.mp ht _ hv hx).trans (map_zero i).symm)
  exact (congrArg (Coinvariants.mk ρ) hzero).trans (map_zero _)

/-- Apply the two tests to the inclusion of a subrepresentation and use the
trace to construct an equivariant retraction. -/
theorem isComplemented_of_fixed_tests [FiniteDimensional k V] (D : Subrepresentation ρ)
    (hd : let T := (linHom D.toRepresentation D.toRepresentation).dual
          Disjoint T.invariants (Coinvariants.ker T))
    (ht : let T := linHom D.toRepresentation ρ
          Disjoint T.invariants (Coinvariants.ker T)) :
    IsComplemented D := by
  apply isComplemented_of_coinvariants_injective D
  refine injective_coinvariants_of_fixed_tests _ _ _ ?_ hd ht
  intro a b h
  exact LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun h v)

end EtaleCohomology.Lefschetz
