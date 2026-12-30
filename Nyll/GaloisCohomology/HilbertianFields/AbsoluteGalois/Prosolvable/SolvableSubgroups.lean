/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.Prosolvable.NormalSubgroups
import Nyll.ProCGroups.FiniteGroups.AllFinite

/-!
# Abstractly solvable subgroups

Even a nonclosed subgroup of a profinite group has a basis of finite
quotients. If the subgroup is solvable as an abstract group, all these
quotients are solvable.
-/

@[expose] public section

namespace HilbertianFields

open ProCGroups.ProC ProCGroups.FiniteGroupClass

/-- Any abstractly solvable subgroup of a profinite group has a basis
of finite solvable quotients, without a compactness assumption on the subgroup. -/
theorem prosolvable_subgroup_of_solvable {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (H : Subgroup G) [Group.IsSolvable H] : HasOpenNormalBasisInClass solvable H := by
  intro W hW hw
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hW
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_sub_open_nhds_of_one hV hw
  let j : H →ₜ* G := ⟨H.subtype, continuous_subtypeVal⟩
  let S := (OpenNormalSubgroupInClass.of_allFinite U).comap allFinite_hereditary j
  exact ⟨S.val, fun _ hx ↦ hU hx, S.property, inferInstance⟩

variable {K : Type*} [Field K]

/-- The absolute Galois group of a Hilbertian field is not solvable
as an abstract group. -/
theorem IsHilbertian.not_solvable (hK : IsHilbertian K) (Ω : Type*)
    [Field Ω] [Algebra K Ω] [IsSepClosure K Ω] : ¬ Group.IsSolvable Gal(Ω/K) := by
  let : TopologicalSpace (Equiv.Perm (Fin 5)) := ⊥
  obtain ⟨f, hf⟩ := hK.exists_surjective_perm Ω (Fin 5)
  exact fun _ ↦ Equiv.Perm.not_isSolvable_fin_5
    (Group.isSolvable_of_surjective (f := f.toMonoidHom) hf)

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- A nontrivial normal subgroup of an absolute Galois group over a
Hilbertian field is not solvable, even as an abstract group. -/
theorem IsHilbertian.not_solvable_of_normal (hK : IsHilbertian K)
    {N : Subgroup Gal(Ω/K)} [N.Normal] (hN : N ≠ ⊥) : ¬ Group.IsSolvable N :=
  fun _ ↦ hN (hK.normal_eq_bot_of_prosolvable (prosolvable_subgroup_of_solvable N))

end HilbertianFields
