/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RepresentationTheory.Semisimple
import Mathlib.Order.Bounds.OrderIso
import Mathlib.RingTheory.Artinian.Module

/-!
# Geometric semisimplicity from splitting over a normal subgroup

In the application to Weil II, §3.4, the arithmetic fundamental group acts on the
stalk of a pure sheaf. The weight argument splits arithmetic subrepresentations
after restriction to the geometric fundamental group. Only the geometric socle
needs such a splitting.
-/

public section

namespace EtaleCohomology

open scoped MonoidAlgebra

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) (H : Subgroup G) [H.Normal]

/-- Pullback by an element of the ambient group preserves the lattice of
subrepresentations of the normal subgroup. -/
private def normalSubrepresentationPreimage (g : G) :
    Subrepresentation (ρ.comp H.subtype) ≃o Subrepresentation (ρ.comp H.subtype) :=
  let pull (a : G) (W : Subrepresentation (ρ.comp H.subtype)) :
      Subrepresentation (ρ.comp H.subtype) :=
    { toSubmodule := W.toSubmodule.comap (ρ a)
      apply_mem_toSubmodule := by
        intro h v hv
        let b : H := ⟨a * h.val * a⁻¹, Subgroup.Normal.conj_mem h.val h.property a⟩
        have he : b.val * a = a * h.val := inv_mul_cancel_right _ _
        change ρ a (ρ h.val v) ∈ W.toSubmodule
        rw [← mul_apply_eq_comp, ← map_mul, ← he, map_mul, mul_apply_eq_comp]
        exact W.apply_mem_toSubmodule b hv }
  { toFun := pull g
    invFun := pull g⁻¹
    left_inv := by
      intro W
      apply SetLike.ext
      intro v
      change ρ g (ρ g⁻¹ v) ∈ W ↔ v ∈ W
      rw [ρ.self_inv_apply]
    right_inv := by
      intro W
      apply SetLike.ext
      intro v
      change ρ g⁻¹ (ρ g v) ∈ W ↔ v ∈ W
      rw [ρ.inv_self_apply]
    map_rel_iff' := by
      intro W U
      exact ((ρ.apply_bijective g).surjective.forall (p := fun v => v ∈ W → v ∈ U)).symm }

/-- Let `H` be normal in `G`. If every `G`-stable subspace splits off after
restriction to `H`, the restricted representation is semisimple. -/
theorem isSemisimple_restrict_normal_of_split [FiniteDimensional k V]
    (hsplit : ∀ W : Subrepresentation (ρ.comp H.subtype),
      (∀ g v, v ∈ W → ρ g v ∈ W) → IsComplemented W) :
    Representation.IsSemisimpleRepresentation (ρ.comp H.subtype) := by
  let σ : Representation k H V := ρ.comp H.subtype
  let e : Subrepresentation σ ≃o Submodule k[H] σ.asModule :=
    Subrepresentation.subrepresentationSubmoduleOrderIso
  let S := e.symm (sSup {A | IsAtom A})
  have hS : IsLUB {A | IsAtom A} S := by
    simpa only [Set.preimage_ofPred_eq, OrderIso.isAtom_iff] using
      e.isLUB_preimage'.mpr (isLUB_sSup {A | IsAtom A})
  -- Every element of G permutes the simple H-subrepresentations.
  have stable (g : G) (v : V) (hv : v ∈ S) : ρ g v ∈ S := by
    let f := normalSubrepresentationPreimage ρ H g
    have hle : S ≤ f S := by
      apply hS.2
      intro A hA
      exact f.symm_apply_le.mp (hS.1 ((f.symm.isAtom_iff A).mpr hA))
    exact hle hv
  obtain ⟨W, hW⟩ := hsplit S stable
  -- Any nonzero complement contains a simple subrepresentation, which lies in the socle.
  have : IsArtinian k[H] σ.asModule := isArtinian_of_tower k inferInstance
  have : IsAtomic (Subrepresentation σ) := e.isAtomic_iff.mpr inferInstance
  have htop : S = ⊤ := by
    rcases eq_bot_or_exists_atom_le W with h | ⟨A, hA, hle⟩
    · simpa only [h, sup_bot_eq] using hW.sup_eq_top
    · exact (hA.ne_bot (bot_unique (hW.disjoint (hS.1 hA) hle))).elim
  rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule,
    isSemisimpleModule_iff]
  apply complementedLattice_of_sSup_atoms_eq_top
  exact e.symm.injective (htop.trans e.symm.map_top.symm)

end EtaleCohomology
