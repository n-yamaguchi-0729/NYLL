/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.Solvable
public import Nyll.ProCGroups.ProC.Subgroups.Closed

/-!
# Solvable quotients and dense subgroups

For groups which need not be complete, the hypothesis is an identity
neighborhood basis of open normal subgroups with finite solvable quotients.
It passes to profinite groups admitting a dense continuous image.
-/

@[expose] public section

namespace HilbertianFields

open ProCGroups ProCGroups.ProC ProCGroups.FiniteGroupClass

variable {G Q : Type*} [Group G] [TopologicalSpace G] [Group Q] [TopologicalSpace Q]

/-- A discrete continuous quotient of a group with a prosolvable basis
is solvable, in any universe. -/
theorem solvable_of_discrete_quotient [DiscreteTopology Q]
    (hG : HasOpenNormalBasisInClass solvable G) (f : G →ₜ* Q)
    (hf : Function.Surjective f) : Group.IsSolvable Q := by
  let e := QuotientGroup.quotientKerEquivOfSurjective f.toMonoidHom hf
  have : Group.IsSolvable (G ⧸ f.toMonoidHom.ker) :=
    (hG.quotient_mem solvable_formation (OpenNormalSubgroup.ker f)).2
  exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective

/-- A profinite group with a dense continuous image of a group with
a prosolvable basis is prosolvable. -/
theorem prosolvable_of_denseRange [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q]
    [TotallyDisconnectedSpace Q] (f : G →ₜ* Q) (hf : DenseRange f)
    (hG : HasOpenNormalBasisInClass solvable G) : HasOpenNormalBasisInClass solvable Q := by
  apply HasOpenNormalBasisInClass.of_allOpenNormalQuotients
  intro U
  let q : Q →ₜ* Q ⧸ (U : Subgroup Q) :=
    ⟨QuotientGroup.mk' _, continuous_quotient_mk'⟩
  have : DiscreteTopology (Q ⧸ (U : Subgroup Q)) :=
    QuotientGroup.discreteTopology U.toOpenSubgroup.isOpen'
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  exact ⟨openNormalSubgroup_finiteQuotient U, solvable_of_discrete_quotient hG (q.comp f)
    (denseRange_discrete.mp (hq.denseRange.comp hf q.continuous))⟩

end HilbertianFields
