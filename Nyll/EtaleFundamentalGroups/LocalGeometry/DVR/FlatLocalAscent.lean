/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Regular.Flat
public import Nyll.SchemeTheory.LocalGeometry.RegularLocal.SystemDomain
import StacksFrontier.RingTheory.DiscreteValuationRing.TFAE
import StacksFrontier.RingTheory.RegularLocalRing.FlatLocalHom

/-!
# DVR ascent along a flat local map

When the source maximal ideal generates the target maximal ideal, the
closed fibre is the target residue field. Stacks' regularity ascent and
dimension formula make the target a one-dimensional regular local ring.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

open IsLocalRing

universe uV uW

/-- A Noetherian local flat algebra over a DVR is a DVR when the mapped
source maximal ideal is the target maximal ideal.

The domain structure of the target follows from its regularity. -/
theorem
    exists_isDomain_isDiscreteValuationRing_of_flat_local_of_map_maximalIdeal_eq
    {V : Type uV} {W : Type uW}
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [CommRing W] [Algebra V W] [IsLocalRing W] [IsNoetherianRing W]
    [Module.Flat V W] [IsLocalHom (algebraMap V W)]
    (hmax :
      (maximalIdeal V).map (algebraMap V W) = maximalIdeal W) :
    ∃ hdomainW : IsDomain W,
      letI : IsDomain W := hdomainW
      IsDiscreteValuationRing W := by
  have hregFibre : IsRegularLocalRing (ClosedFibre V W) := by
    change IsRegularLocalRing (W ⧸ (maximalIdeal V).map (algebraMap V W))
    rw [hmax]
    exact inferInstanceAs (IsRegularLocalRing (ResidueField W))
  have hdimFibre : ringKrullDim (ClosedFibre V W) = 0 := by
    change ringKrullDim (W ⧸ (maximalIdeal V).map (algebraMap V W)) = 0
    rw [hmax]
    exact ringKrullDim_eq_zero_of_field (ResidueField W)
  have : IsRegularLocalRing W :=
    isRegularLocalRing_of_flat_of_closedFibre V W inferInstance hregFibre inferInstance
  have hdim : ringKrullDim W = 1 := by
    rw [ringKrullDim_eq_add_ringKrullDim_closedFibre V W inferInstance,
      IsDiscreteValuationRing.ringKrullDim_eq_one V, hdimFibre, add_zero]
  apply ((isDiscreteValuationRing_tfae W).out 3 1).mp
  exact ⟨inferInstance, hdim⟩

end EtaleFundamentalGroups

end
