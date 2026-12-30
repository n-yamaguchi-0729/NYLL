/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Abelian.Center
public import Nyll.GaloisCohomology.HilbertianFields.Galois.FiniteExtension
public import Nyll.ProCGroups.FiniteStepSolvableQuotients.SlimnessAndTorsion

/-!
# Centers of open Galois subgroups

The center criterion survives finite separable changes of the ground
field. Equivalently, a Galois extension of a Hilbertian field that
fails to be Hilbertian must have a slim Galois group.
-/

@[expose] public section

namespace HilbertianFields

open IntermediateField ProCGroups.FiniteStepSolvableQuotients

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsGalois K Ω]

/-- It suffices to have a nontrivial center in one open subgroup of the
Galois group. -/
theorem IsHilbertian.of_open_center_ne_bot (hK : IsHilbertian K)
    (H : OpenSubgroup Gal(Ω/K)) (h : Subgroup.center ↥(H : Subgroup Gal(Ω/K)) ≠ ⊥) :
    IsHilbertian Ω := by
  let F := fixedField (H : Subgroup Gal(Ω/K))
  have he : F.fixingSubgroup = (H : Subgroup Gal(Ω/K)) :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨H.toSubgroup, H.isClosed⟩
  have : FiniteDimensional K F :=
    (InfiniteGalois.isOpen_iff_finite F).mp (by rw [he]; exact H.isOpen)
  have : Nontrivial (Subgroup.center F.fixingSubgroup) := by
    rw [he, Subgroup.nontrivial_iff_ne_bot]
    exact h
  apply (hK.finite_extension F).of_center_ne_bot
  exact (Subgroup.nontrivial_iff_ne_bot _).mp
    (Subgroup.centerCongr F.fixingSubgroupEquiv).injective.nontrivial

/-- A non-Hilbertian Galois extension of a Hilbertian field has a slim
Galois group. -/
theorem IsHilbertian.isSlim_of_not_isHilbertian (hK : IsHilbertian K)
    (hΩ : ¬ IsHilbertian Ω) : IsSlim Gal(Ω/K) := by
  apply isSlim_of_openSubgroups_center_eq_bot
  intro H
  exact of_not_not fun h ↦ hΩ (hK.of_open_center_ne_bot H h)

end HilbertianFields
