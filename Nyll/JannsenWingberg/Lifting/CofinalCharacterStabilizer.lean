/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ProCGroups.FiniteGroups.AllFinite
public import Nyll.ProCGroups.ProC.Quotients.ClosedSubgroupNeighborhoods
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom

/-! # Open stabilizers of continuous kernel characters

A continuous character of a closed normal subgroup is invariant under a sufficiently small
open normal subgroup of the ambient group. If it is invariant under the kernel of a marking,
the small stabilizer can be taken as the preimage of an open normal subgroup of the target.
-/

@[expose] public section

noncomputable section

namespace JannsenWingberg

open ProCGroups ProCGroups.ProC

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
  {D : Type v} [Group D] [TopologicalSpace D] [DiscreteTopology D]

/-- A continuous discrete-valued character is fixed by a sufficiently small open subgroup. -/
theorem exists_openNormal_invariant_character (R : ClosedSubgroup G) [R.Normal]
    (χ : R →ₜ* D) :
    ∃ W : OpenNormalSubgroup G, ∀ w ∈ (W : Subgroup G), ∀ r : R,
      χ (MulAut.conjNormal w r) = χ r := by
  let K := (OpenNormalSubgroup.ker χ).toOpenSubgroup
  obtain ⟨W, hW⟩ := exists_openNormalSubgroupInClass_inter_closedSubgroup_le
    (hasOpenNormalBasisInClass_allFinite (G := G)) R K
  refine ⟨W.val, ?_⟩
  intro w hw r
  have hmem : ((MulAut.conjNormal w r * r⁻¹ : R) : G) ∈ (W.val : Subgroup G) := by
    change w * r.val * w⁻¹ * r.val⁻¹ ∈ (W.val : Subgroup G)
    rw [mul_assoc w r.val w⁻¹, mul_assoc w (r.val * w⁻¹) r.val⁻¹]
    exact (W.val : Subgroup G).mul_mem hw (W.val.isNormal'.conj_mem (w⁻¹) (inv_mem hw) r.val)
  have hχ : χ (MulAut.conjNormal w r * r⁻¹) = 1 := hW hmem
  rw [map_mul, map_inv] at hχ
  exact mul_inv_eq_one.mp hχ

/-- A character invariant under the kernel of a marking is invariant over an open normal
subgroup of its target. -/
theorem exists_openNormal_target_invariant_character
    {T : Type w} [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [T2Space T]
    (π : G →ₜ* T) (hπ : Function.Surjective π) (R : ClosedSubgroup G) [R.Normal]
    (χ : R →ₜ* D)
    (hχ : ∀ g ∈ π.toMonoidHom.ker, ∀ r : R, χ (MulAut.conjNormal g r) = χ r) :
    ∃ J : OpenNormalSubgroup T, ∀ g : G, π g ∈ (J : Subgroup T) → ∀ r : R,
      χ (MulAut.conjNormal g r) = χ r := by
  obtain ⟨W, hW⟩ := exists_openNormal_invariant_character R χ
  let J := OpenNormalSubgroup.map π
    (ProCGroups.ContinuousMonoidHom.isOpenMap_of_surjective_compact_t2 π hπ) hπ W
  refine ⟨J, ?_⟩
  intro g hg r
  obtain ⟨w, hw, hwg⟩ := hg
  let k := g * w⁻¹
  have hk : k ∈ π.toMonoidHom.ker := by
    apply MonoidHom.mem_ker.mpr
    change π (g * w⁻¹) = 1
    rw [map_mul, map_inv, show π w = π g from hwg, mul_inv_cancel]
  have hkw : k * w = g := by rw [show k = g * w⁻¹ from rfl, mul_assoc, inv_mul_cancel, mul_one]
  have hconj : MulAut.conjNormal g r = MulAut.conjNormal k (MulAut.conjNormal w r) := by
    apply Subtype.ext
    rw [← hkw]
    change (k * w) * r.val * (k * w)⁻¹ = k * (w * r.val * w⁻¹) * k⁻¹
    simp only [mul_inv_rev, mul_assoc]
  exact (congrArg χ hconj).trans ((hχ k hk _).trans (hW w hw r))

end JannsenWingberg
