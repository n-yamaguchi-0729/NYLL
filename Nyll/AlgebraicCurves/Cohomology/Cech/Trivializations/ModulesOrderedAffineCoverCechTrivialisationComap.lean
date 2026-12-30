/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Basic
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.OrderedAffineCoverCochainPullback
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.CechObstruction

public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineRefinement
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackPreimageIsoTensorUnit

/-! # An ordered cover trivializing a line bundle over a finite map -/

public section

open CategoryTheory TopologicalSpace
universe u

namespace AlgebraicGeometry.Scheme.Modules

theorem exists_orderedAffineCover_nonempty_cechTrivialisation_comap_of_isInvertible
    {X X₀ : Scheme.{u}} [CompactSpace X] (g : X₀ ⟶ X) [IsFinite g]
    (𝓛₀ : X₀.Modules) (h𝓛₀ : Scheme.Modules.IsInvertible 𝓛₀) :
    ∃ 𝒰 : X.OrderedAffineCover, Nonempty (Scheme.Modules.CechTrivialisation (𝒰.preimage g) 𝓛₀) := by
  choose V mem triv using
    IsInvertible.exists_nonempty_pullback_preimage_iso_tensorUnit_of_isFinite g h𝓛₀
  have cover : (⨆ x, V x) = ⊤ := top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ⟨x, mem x⟩
  obtain ⟨U, refines, le⟩ := OrderedAffineCover.exists_refining_opens V cover
  refine ⟨U, ⟨fun i => ?_⟩⟩
  have sub := Scheme.Hom.preimage_mono g (le i)
  exact restrictTrivialisation 𝓛₀ _ _ (X₀.homOfLE sub) (X₀.homOfLE_ι sub)
    (triv (refines i)).some

end AlgebraicGeometry.Scheme.Modules
