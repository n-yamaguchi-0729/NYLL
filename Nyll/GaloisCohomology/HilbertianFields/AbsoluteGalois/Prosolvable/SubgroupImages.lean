/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.Prosolvable.DenseImages
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.SmallSubgroups

/-!
# Images in profinite groups

Even when the source subgroup is not closed, a prosolvable basis
ensures that its image has prosolvable closure in a profinite target.
-/

@[expose] public section

namespace HilbertianFields

open ProCGroups.ProC ProCGroups.FiniteGroupClass

variable {G Q : Type*} [Group G] [TopologicalSpace G] [Group Q] [TopologicalSpace Q]
  [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]

/-- The closure of a continuous image of a subgroup with a prosolvable
basis in a profinite group is prosolvable. -/
theorem prosolvable_closure_map (f : G →ₜ* Q) {H : Subgroup G}
    (hs : HasOpenNormalBasisInClass solvable H) :
    HasOpenNormalBasisInClass solvable (H.map f.toMonoidHom).topologicalClosure := by
  let S := H.map f.toMonoidHom
  let j : S →ₜ* S.topologicalClosure :=
    ⟨Subgroup.inclusion S.le_topologicalClosure, continuous_subtypeVal.subtype_mk _⟩
  have : CompactSpace S.topologicalClosure :=
    S.isClosed_topologicalClosure.isClosedEmbedding_subtypeVal.compactSpace
  have hj : DenseRange j :=
    (denseRange_inclusion_iff (s := (S : Set Q)) subset_closure).mpr Set.Subset.rfl
  exact prosolvable_of_denseRange (j.comp (subgroupImage f H))
    (hj.comp (subgroupImage_surjective f H).denseRange j.continuous) hs

/-- In a profinite group, a subgroup with a prosolvable basis has
prosolvable closure. -/
theorem prosolvable_topologicalClosure [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] {H : Subgroup G} (hH : HasOpenNormalBasisInClass solvable H) :
    HasOpenNormalBasisInClass solvable H.topologicalClosure := by
  have hi : (ContinuousMonoidHom.id G).toMonoidHom = MonoidHom.id G := rfl
  have h := prosolvable_closure_map (ContinuousMonoidHom.id G) hH
  rwa [hi, Subgroup.map_id] at h

end HilbertianFields
