/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Completion.Coskeleton
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Uniqueness above the coskeleton cutoff

The boundary inclusion of an (n+1)-simplex is an isomorphism on
n-truncations. Therefore a simplex of an n-coskeleton in degree n+1
is determined by its faces.
-/

@[expose] public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace EtaleHomotopy.Whitehead

variable {n : ℕ} {Z : SSet.{u}}

/-- The next boundary and simplex have the same truncated diagram. -/
theorem truncation_boundary (n : ℕ) :
    IsIso ((SSet.truncation n).map (boundary.{u} (n + 1)).ι) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨⟨d⟩, hd⟩⟩
  apply (isIso_iff_bijective _).mpr
  refine ⟨fun _ _ h ↦ Subtype.ext h, fun y ↦ ⟨⟨y, ?_⟩, rfl⟩⟩
  change y ∈ (boundary (n + 1)).obj (op ⦋d⦌)
  rw [boundary_obj_eq_univ d (n + 1) (Nat.lt_succ_of_le hd)]
  exact Set.mem_univ _

/-- A simplex one degree above the cutoff is determined by its faces. -/
theorem coskeleton_faces_ext {y z : (SSet.cosk n).obj Z _⦋n + 1⦌}
    (h : ∀ j : Fin (n + 2), ((SSet.cosk n).obj Z).δ j y =
      ((SSet.cosk n).obj Z).δ j z) : y = z := by
  have := truncation_boundary.{u} n
  apply SSet.yonedaEquiv.symm.injective
  apply Coskeleton.hom_ext n (boundary (n + 1)).ι
  refine boundary.hom_ext fun j ↦ ?_
  rw [boundary.ι_ι_assoc, boundary.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm,
    stdSimplex.δ_comp_yonedaEquiv_symm, h]

end EtaleHomotopy.Whitehead
