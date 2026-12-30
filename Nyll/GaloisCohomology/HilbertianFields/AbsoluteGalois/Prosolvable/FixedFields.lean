/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.Prosolvable.SubgroupImages
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.FiniteExtensions
import StacksFrontier.FieldTheory.Galois.SeparableClosureGaloisGroup

/-!
# Prosolvability over fixed fields

The Galois group over the fixed field of a subgroup identifies with
its closure. A basis of finite solvable quotients on that subgroup
therefore suffices for prosolvability over the fixed field.
-/

@[expose] public section

namespace HilbertianFields

open IntermediateField ProCGroups.ProC ProCGroups.FiniteGroupClass

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

/-- A subgroup with a prosolvable basis has prosolvable Galois group
over its fixed field. The subgroup need not be closed. -/
theorem prosolvable_over_fixedField {H : Subgroup Gal(Ω/K)}
    (hs : HasOpenNormalBasisInClass solvable H) :
    HasOpenNormalBasisInClass solvable Gal(Ω/fixedField H) := by
  rw [← fixedField_topologicalClosure H]
  let e := (InfiniteGalois.fixedFieldGalContinuousMulEquiv
    ⟨H.topologicalClosure, H.isClosed_topologicalClosure⟩).symm
  exact (prosolvable_topologicalClosure hs).ofContinuousMulEquiv e

/-- Prosolvability of a Galois group passes to the relative Galois
group over any intermediate field. -/
theorem prosolvable_over_intermediateField (hs : HasOpenNormalBasisInClass solvable Gal(Ω/K))
    (E : IntermediateField K Ω) : HasOpenNormalBasisInClass solvable Gal(Ω/E) := by
  have hf := prosolvable_over_fixedField
    (hs.of_isClosed_subgroup_of_fullFormation solvable_fullFormation E.fixingSubgroup
      (InfiniteGalois.fixingSubgroup_isClosed E))
  rwa [InfiniteGalois.fixedField_fixingSubgroup] at hf

end HilbertianFields
