/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.Topologies.Etale.Existence

/-!
# A common site for geometric and arithmetic monodromy

The construction of the arithmetic fundamental group action, its
restriction and every comparison at a closed point must use the same
big étale site. The spectra of all residue fields form a small family.
-/

public section

universe u

open AlgebraicGeometry

namespace EtaleCohomology.Families

/-- Choose a site containing both bases, the field of the chosen
geometric point and the residue fields of the arithmetic base. -/
theorem exists_arithmetic_site (Y Z : Scheme.{u}) (K : Type u) [Field K] :
    ∃ B : BigEtaleSite.{u}, B.Contains Y ∧ B.Contains Z ∧
      B.Contains (Spec (.of K)) ∧ ∀ x : Y, B.Contains (Spec (.of (Y.residueField x))) := by
  let R : Set Scheme.{u} := Set.range fun x : Y => Spec (.of (Y.residueField x))
  let S := insert Y (insert Z (insert (Spec (.of K)) R))
  obtain ⟨B, h⟩ := BigEtaleSite.exists_contains_of_small S
  refine ⟨B, h Y (Set.mem_insert _ _), h Z (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),
    h _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))),
    fun x => h _ ?_⟩
  exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (show Spec (.of (Y.residueField x)) ∈ R from ⟨x, rfl⟩)))

end EtaleCohomology.Families
