/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.Prosolvable.NormalSubgroups
public import Nyll.GaloisCohomology.HilbertianFields.AbsoluteGalois.NormalSubgroups

/-!
# Subgroups with a prosolvable subgroup of finite index

Suppose `H` contains a subgroup `P` of finite index with a prosolvable
basis. The closure of `P` is prosolvable and meets `H` in an open subgroup
of `H`. A normal subgroup of the ambient group contained in `H` therefore
meets some open normal subgroup trivially. Slimness forces it to be trivial.
-/

@[expose] public section

namespace HilbertianFields

open ProCGroups.ProC ProCGroups.FiniteGroupClass

variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- A subgroup with a prosolvable subgroup of finite index cannot
contain a nontrivial normal subgroup of the absolute Galois group of
a Hilbertian field. No closedness assumptions are needed, and the
finite-index subgroup need not be open. -/
theorem IsHilbertian.normal_eq_bot_of_le_virtually_prosolvable (hK : IsHilbertian K)
    {N H : Subgroup Gal(Ω/K)} [N.Normal] (hle : N ≤ H) {P : Subgroup H}
    [P.FiniteIndex] (hs : HasOpenNormalBasisInClass solvable P) : N = ⊥ := by
  let S := P.map H.subtype
  have hc : HasOpenNormalBasisInClass solvable S.topologicalClosure :=
    prosolvable_closure_map ⟨H.subtype, continuous_subtypeVal⟩ hs
  let J := S.topologicalClosure.subgroupOf H
  have hPJ : P ≤ J := fun x hx ↦ S.le_topologicalClosure ⟨x, hx, rfl⟩
  have : J.FiniteIndex := Subgroup.finiteIndex_of_le hPJ
  have ho : IsOpen (J : Set H) := J.isOpen_of_isClosed_of_finiteIndex
    (S.isClosed_topologicalClosure.preimage continuous_subtypeVal)
  obtain ⟨W, hW, hJ⟩ := isOpen_induced_iff.mp ho
  have hw : (1 : Gal(Ω/K)) ∈ W := show (1 : H) ∈ Subtype.val ⁻¹' W from hJ.symm ▸ J.one_mem
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_sub_open_nhds_of_one hW hw
  have hi : N ⊓ (U : Subgroup Gal(Ω/K)) ≤ S.topologicalClosure := by
    intro x hx
    have hxH : (⟨x, hle hx.1⟩ : H) ∈ Subtype.val ⁻¹' W := hU hx.2
    rw [hJ] at hxH
    exact hxH
  have htriv := hK.normal_eq_bot_of_le_prosolvable hi hc
  have hcomm : N ≤ Subgroup.centralizer (U : Set Gal(Ω/K)) :=
    Subgroup.commutator_eq_bot_iff_le_centralizer.mp
      (le_bot_iff.mp ((Subgroup.commutator_le_inf N (U : Subgroup Gal(Ω/K))).trans htriv.le))
  exact bot_unique (hcomm.trans (hK.isSlim Ω U.toOpenSubgroup).le)

end HilbertianFields
