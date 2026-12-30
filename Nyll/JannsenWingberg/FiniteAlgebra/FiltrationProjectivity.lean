/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Module.Projective
public import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Algebra.Module.Submodule.Equiv

/-! # Projectivity from a finite filtration with projective grades -/

public section

namespace ProCGroups.FiniteAlgebra

/-- A finite descending filtration to zero with projective successive quotients consists
of projective submodules. This applies over the actual group algebra without semisimplicity. -/
theorem projective_of_finite_descending_filtration {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] (U : ℕ → Submodule R M) (hU : Antitone U) (n : ℕ) (hn : U n = ⊥)
    (hP : ∀ i < n, Module.Projective R (U i ⧸ (U (i + 1)).comap (U i).subtype)) :
    ∀ i ≤ n, Module.Projective R (U i) := by
  have hreverse (j : ℕ) : ∀ i, i + j = n → Module.Projective R (U i) := by
    induction j with
    | zero =>
      intro i hi
      have he : i = n := hi
      subst i
      rw [hn]
      infer_instance
    | succ j ih =>
      intro i hi
      let W := (U (i + 1)).comap (U i).subtype
      let q := W.mkQ
      let : Module.Projective R (U (i + 1)) := ih (i + 1) (by omega)
      let : Module.Projective R W :=
        Module.Projective.of_equiv (Submodule.comapSubtypeEquivOfLe (hU (Nat.le_succ i))).symm
      let : Module.Projective R (U i ⧸ W) := hP i (by omega)
      obtain ⟨s, hs⟩ := Module.projective_lifting_property q (LinearMap.id (R := R))
        W.mkQ_surjective
      have hq (x : U i ⧸ W) : q (s x) = x := DFunLike.congr_fun hs x
      let r : U i →ₗ[R] W :=
        (LinearMap.id - s.comp q).codRestrict W (fun x => by
          apply (Submodule.Quotient.mk_eq_zero W).mp
          change q (x - s (q x)) = 0
          rw [map_sub, hq, sub_self])
      apply Module.Projective.of_split (r.prod q) (W.subtype.coprod s)
      apply LinearMap.ext
      intro x
      change (x - s (q x)) + s (q x) = x
      exact sub_add_cancel x (s (q x))
  intro i hi
  exact hreverse (n - i) i (Nat.add_sub_of_le hi)

end ProCGroups.FiniteAlgebra
