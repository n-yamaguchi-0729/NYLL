/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Semisimple

/-!
# The intersection pairing on monodromy invariants

Deligne, *La conjecture de Weil II*, Lemma 4.1.4. The argument works for arbitrary
groups and for both symmetric and alternating intersection pairings.
-/

public section

namespace EtaleCohomology.Lefschetz

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) [ρ.IsSemisimpleRepresentation]

/-- An invariant functional is determined by its values on fixed vectors.
Indeed a stable complement to its kernel consists of fixed vectors. -/
private theorem invariant_functional_vanishes (f : V →ₗ[k] k)
    (hf : ∀ g v, f (ρ g v) = f v) (h : ∀ v : ρ.invariants, f v = 0) (x : V) :
    f x = 0 := by
  let K : Subrepresentation ρ :=
    { toSubmodule := f.ker
      apply_mem_toSubmodule := fun g v hv => (hf g v).trans hv }
  obtain ⟨W, hW⟩ := exists_isCompl K
  have hsup : K.toSubmodule ⊔ W.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hW.sup_eq_top
  have hinf : K.toSubmodule ⊓ W.toSubmodule = ⊥ :=
    congrArg Subrepresentation.toSubmodule hW.inf_eq_bot
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ K.toSubmodule ⊔ W.toSubmodule by rw [hsup]; exact Submodule.mem_top)
  have hfix : v ∈ ρ.invariants := by
    refine (ρ.mem_invariants v).mpr fun g => sub_eq_zero.mp ?_
    apply (Submodule.mem_bot (R := k)).mp
    rw [← hinf]
    refine ⟨?_, W.toSubmodule.sub_mem (W.apply_mem_toSubmodule g hv) hv⟩
    change f (ρ g v - v) = 0
    rw [map_sub, hf, sub_self]
  change f u = 0 at hu
  rw [map_add, hu, zero_add]
  exact h ⟨v, hfix⟩

/-- On a semisimple representation, an invariant nondegenerate bilinear form
restricts to a nondegenerate form on the fixed subspace (Weil II, 4.1.4). -/
theorem nondegenerate_restrict_invariants (B : LinearMap.BilinForm k V) (hB : B.Nondegenerate)
    (hinv : ∀ g x y, B (ρ g x) (ρ g y) = B x y) :
    (B.restrict ρ.invariants).Nondegenerate := by
  have left (F : LinearMap.BilinForm k V) (hF : F.SeparatingLeft)
      (h : ∀ g x y, F (ρ g x) (ρ g y) = F x y) :
      (F.restrict ρ.invariants).SeparatingLeft := by
    intro x hx
    apply Subtype.ext
    apply hF x.val
    refine invariant_functional_vanishes ρ (F x.val) ?_ (fun y => hx y)
    intro g y
    have he := h g x.val y
    rw [(ρ.mem_invariants x.val).mp x.property g] at he
    exact he
  exact ⟨left B hB.1 hinv, left B.flip hB.2 (fun g x y => hinv g y x)⟩

end EtaleCohomology.Lefschetz
