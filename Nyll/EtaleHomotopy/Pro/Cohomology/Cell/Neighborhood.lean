/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Closed
public import Nyll.EtaleHomotopy.Pro.Cohomology.Cell.Radial
public import Nyll.EtaleHomotopy.Pro.Cohomology.Excision.Paths

/-!
# Neighborhood deformation of the realized boundary

Transporting the radial deformation through barycentric coordinates
gives an open neighborhood deformation retraction for every realized
simplex boundary, including the empty boundary in dimension zero.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Topology

universe u

namespace EtaleHomotopy.Cell

/-- The open neighborhood obtained by deleting the barycenter. -/
def neighborhood (n : ℕ) : Set (ambient.{u} n) := coords n ⁻¹' punctured n

/-- The barycentric coordinates of a point in the open neighborhood. -/
def coordinates (n : ℕ) : C(neighborhood.{u} n, punctured n) :=
  ⟨fun x ↦ ⟨coords n x.val, x.property⟩,
    ((coords n).continuous.comp continuous_subtypeVal).subtype_mk _⟩

/-- The radial deformation in the realized simplex. -/
def deform (n : ℕ) : C(neighborhood.{u} n × unitInterval, neighborhood n) where
  toFun z := ⟨(coords n).symm (radial (coordinates n z.1) z.2), by
    change coords n ((coords n).symm _) ∈ punctured n
    rw [Homeomorph.apply_symm_apply]
    exact radial_mem _ _⟩
  continuous_toFun := ((coords n).symm.continuous.comp
    ((continuous_radial n).comp (((coordinates n).continuous.comp continuous_fst).prodMk
      continuous_snd))).subtype_mk _

/-- Each simplicial boundary inclusion realizes to a closed embedding
with an explicit neighborhood deformation retraction. -/
def neighborhoodDeformation (n : ℕ) : NeighborhoodDeformation (inclusion.{u} n) := by
  have ho : IsOpen (neighborhood.{u} n) :=
    (isOpen_punctured n).preimage (coords n).continuous
  have hu : Set.range (inclusion.{u} n) ⊆ neighborhood n := by
    rw [range_inclusion]
    exact Set.preimage_mono (rim_subset_punctured n)
  refine NeighborhoodDeformation.ofPaths (inclusion_closed n) _ ho hu (deform n).curry ?_ ?_ ?_
  · intro x
    rw [range_inclusion]
    change coords n ((coords n).symm (radial (coordinates n x) 0)) ∈ rim n
    rw [Homeomorph.apply_symm_apply]
    exact radial_zero _
  · intro x
    apply Subtype.ext
    change (coords n).symm (radial (coordinates n x) 1) = x.val
    rw [radial_one]
    exact (coords n).symm_apply_apply _
  · intro x hx s
    rw [range_inclusion] at hx
    apply Subtype.ext
    change (coords n).symm (radial (coordinates n x) s) = x.val
    rw [radial_fixed (coordinates n x) (show (coordinates n x).val ∈ rim n from hx)]
    exact (coords n).symm_apply_apply _

end EtaleHomotopy.Cell
