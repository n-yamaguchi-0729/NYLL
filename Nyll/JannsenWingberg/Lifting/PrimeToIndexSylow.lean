/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.GroupTheory.Sylow
public import Nyll.ProCGroups.ProC.InverseLimits.Predicates

/-! # Open subgroups on which a finite action has p-group image -/

public section

namespace JannsenWingberg

open ProCGroups ProCGroups.ProC

variable {G D : Type*} [Group G] [TopologicalSpace G] [Group D] [TopologicalSpace D]
  [Finite D] [DiscreteTopology D]

/-- A finite quotient has p-group image on an open subgroup of index prime to `p`
containing any specified pro-`p` subgroup. -/
theorem exists_openSubgroup_primeToIndex_with_pGroup_image (p : ℕ) [Fact p.Prime]
    (ρ : G →ₜ* D) (P : Subgroup G) (hP : HasPGroupOpenNormalBasis p P) :
    ∃ S : OpenSubgroup G, P ≤ S.toSubgroup ∧ ¬ p ∣ S.toSubgroup.index ∧
      IsPGroup p (S.toSubgroup.map ρ.toMonoidHom) := by
  let R := ρ.toMonoidHom.range
  let f : G →ₜ* R :=
    ⟨ρ.toMonoidHom.rangeRestrict, ρ.continuous_toFun.subtype_mk _⟩
  let fP : P →ₜ* R := f.comp ⟨P.subtype, continuous_subtypeVal⟩
  let K := OpenNormalSubgroup.ker fP
  have hK := hP.quotient_mem (FiniteGroupClass.pGroup_formation p) K
  have hImg : IsPGroup p fP.toMonoidHom.range :=
    hK.2.of_equiv (QuotientGroup.quotientKerEquivRange fP.toMonoidHom)
  obtain ⟨V, hV⟩ := hImg.exists_le_sylow
  let S : OpenSubgroup G := ⟨(V : Subgroup R).comap f.toMonoidHom,
    (isOpen_discrete ((V : Subgroup R) : Set R)).preimage f.continuous_toFun⟩
  have hf : Function.Surjective f := MonoidHom.rangeRestrict_surjective ρ.toMonoidHom
  have hIndex : S.toSubgroup.index = (V : Subgroup R).index :=
    Subgroup.index_comap_of_surjective (V : Subgroup R) hf
  refine ⟨S, ?_, hIndex.symm ▸ V.not_dvd_index, ?_⟩
  · intro x hx
    exact hV ⟨⟨x, hx⟩, rfl⟩
  · apply (V.isPGroup.map R.subtype).to_le
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨f g, hg, rfl⟩

end JannsenWingberg
