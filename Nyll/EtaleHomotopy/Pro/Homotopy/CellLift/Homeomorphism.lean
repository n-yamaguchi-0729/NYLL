/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Homotopy.CellLift.Coordinates
public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Closed

/-!
# Cubical model of the realized simplex pair

The radial coordinates are continuous, including at the origin by
squeezing each rescaled coordinate. They take the cubical boundary
onto the image of the realized simplicial boundary.
-/

@[expose] public section

noncomputable section

open Convexity Topology Filter
open scoped unitInterval

universe u

namespace EtaleHomotopy.CellLift

open Subdivision Scale Cell

variable {m : ℕ} [NeZero m]

@[fun_prop]
theorem continuous_peak : Continuous (fun x : Fin m → I ↦ peak (values x)) :=
  Continuous.finset_sup'_apply (f := fun i (x : Fin m → I) ↦ values x i)
    Finset.univ_nonempty (by intros; unfold values; fun_prop)

/-- Continuity of the rescaled coordinates at the origin follows by squeezing. -/
@[fun_prop]
theorem continuous_shrink (i : Fin m) :
    Continuous (fun x : Fin m → I ↦ shrink (values x) i) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hc (i : Fin m) : Continuous (fun x : Fin m → I ↦ values x i) := by
    unfold values
    fun_prop
  by_cases h : ∑ j, values x j = 0
  · have hi := zero_of_sum _ (values_nonneg x) h i
    have e : shrink (values x) i = 0 :=
      le_antisymm ((shrink_le _ (values_nonneg x) i).trans_eq hi)
        (shrink_nonneg _ (values_nonneg x) i)
    rw [ContinuousAt, e]
    have hu : Tendsto (fun x : Fin m → I ↦ values x i) (𝓝 x) (𝓝 0) :=
      hi ▸ (hc i).continuousAt
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun y ↦ shrink_nonneg _ (values_nonneg y) i) (fun y ↦ shrink_le _ (values_nonneg y) i)
  · have hs : Continuous (fun x : Fin m → I ↦ ∑ j, values x j) :=
      continuous_finsetSum _ (fun j _ ↦ hc j)
    exact (continuous_peak.continuousAt.div hs.continuousAt h).mul (hc i).continuousAt

@[fun_prop]
theorem continuous_toSimplex : Continuous (toSimplex (m := m)) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
  refine continuous_pi fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i
  · exact continuous_const.sub continuous_peak
  · exact continuous_shrink j

/-- Homeomorphism from a cube to the standard simplex. -/
def cubeHomeo (m : ℕ) [NeZero m] : (Fin m → I) ≃ₜ Simplex m :=
  have : T2Space (Simplex m) := (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  Continuous.homeoOfEquivCompactToT2 (f := cubeEquiv m) continuous_toSimplex

theorem toSimplex_mem_rim (x : Fin m → I) : toSimplex x ∈ rim m ↔ x ∈ Cube.boundary (Fin m) := by
  constructor
  · rintro ⟨i, hi⟩
    revert hi
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · intro h
      obtain ⟨a, ha⟩ := exists_peak (values x)
      rw [toSimplex_zero, ha] at h
      exact ⟨a, Or.inr (Subtype.ext (sub_eq_zero.mp h).symm)⟩
    · intro h
      have e := congrFun (expand_shrink _ (values_nonneg x)) j
      rw [expand, ← toSimplex_succ, h, mul_zero] at e
      exact ⟨j, Or.inl (Subtype.ext e.symm)⟩
  · rintro ⟨i, h | h⟩
    · refine ⟨i.succ, ?_⟩
      rw [toSimplex_succ, shrink, show values x i = 0 from congrArg Subtype.val h, mul_zero]
    · have e : peak (values x) = 1 :=
        le_antisymm (peak_le_one x) ((show 1 = values x i from congrArg Subtype.val h.symm).trans_le
          (le_peak _ _))
      exact ⟨0, by rw [toSimplex_zero, e, sub_self]⟩

/-- Cubical coordinates on the realization of a standard simplex. -/
def disk (m : ℕ) [NeZero m] : (Fin m → I) ≃ₜ ambient.{u} m :=
  (cubeHomeo m).trans (coords m).symm

theorem disk_mem (x : Fin m → I) :
    disk.{u} m x ∈ Set.range (Cell.inclusion m) ↔ x ∈ Cube.boundary (Fin m) := by
  rw [range_inclusion, Set.mem_preimage]
  change coords m ((coords m).symm (toSimplex x)) ∈ rim m ↔ _
  rw [Homeomorph.apply_symm_apply, toSimplex_mem_rim]

theorem disk_symm_mem (x : ambient.{u} m) :
    (disk m).symm x ∈ Cube.boundary (Fin m) ↔ x ∈ Set.range (Cell.inclusion m) := by
  rw [← disk_mem.{u}, Homeomorph.apply_symm_apply]

/-- The cubical boundary is the realization of the simplicial boundary. -/
def boundary (m : ℕ) [NeZero m] : Cube.boundary (Fin m) ≃ₜ shell.{u} m :=
  let e := (inclusion_closed.{u} m).isEmbedding.toHomeomorph
  ((disk m).subtype (fun x ↦ (disk_mem x).symm)).trans e.symm

theorem boundary_spec (x : Cube.boundary (Fin m)) :
    Cell.inclusion m (boundary.{u} m x) = disk m x.val :=
  congrArg Subtype.val ((inclusion_closed.{u} m).isEmbedding.toHomeomorph.apply_symm_apply
    ⟨_, (disk_mem _).mpr x.property⟩)

end EtaleHomotopy.CellLift
