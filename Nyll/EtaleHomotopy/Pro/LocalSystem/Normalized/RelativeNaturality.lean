/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.RelativePull
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.RelativeSequence
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Naturality of the relative cohomology sequence

All three maps of the long exact sequence commute with pullback under
a commutative square. The square is only required to commute, and need
not be cartesian.
-/

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex AlgebraicTopology

universe u

namespace EtaleHomotopy.LocalSystem

variable {A X A' X' : SSet.{u}} (L : LocalSystem X Ab.{u})
  {i : A ⟶ X} {i' : A' ⟶ X'} {a : A' ⟶ A} {b : X' ⟶ X}
  (s : CommSq a i' i b) (n : ℕ)

/-- Pullback on the subspaces with the coefficient identification given by the square. -/
def relativeBoundaryPull :
    (L.pullback i).cohomology n ⟶ ((L.pullback b).pullback i').cohomology n :=
  homologyMap ((alternatingCofaceMapComplex _).map (L.pullAlong a s.w)) n

@[reassoc]
theorem relativeToAbsolute_naturality :
    L.relativeCohomologyPull s n ≫ (L.pullback b).relativeToAbsolute i' n =
      L.relativeToAbsolute i n ≫ L.pullCohomology n b := by
  unfold relativeCohomologyPull relativeToAbsolute
  erw [← Category.assoc, ← homologyMap_comp, relativePull_ι, homologyMap_comp, Category.assoc,
    normalizedCohomologyIso_naturality (L.pull b) n, Category.assoc]
  rfl

@[reassoc]
theorem pullCohomology_relativeBoundaryPull :
    L.pullCohomology n i ≫ L.relativeBoundaryPull s n =
      L.pullCohomology n b ≫ (L.pullback b).pullCohomology n i' := by
  unfold relativeBoundaryPull pullCohomology pullCochains
  erw [← homologyMap_comp, ← homologyMap_comp, ← Functor.map_comp, ← Functor.map_comp,
    L.pull_pullAlong, ← L.pull_comp]
  rfl

@[reassoc]
theorem relativeδ_naturality [Mono i] [Mono i'] :
    L.relativeδ i n ≫ L.relativeCohomologyPull s (n + 1) =
      L.relativeBoundaryPull s n ≫ (L.pullback b).relativeδ i' n := by
  apply (cancel_epi ((L.pullback i).normalizedCohomologyIso n).hom).mp
  unfold relativeδ relativeBoundaryPull
  erw [← Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc,
    ← normalizedCohomologyIso_naturality (L.pullAlong a s.w) n,
    Category.assoc (homologyMap (normalizedCochainsMap (L.pullAlong a s.w)) n),
    Iso.hom_inv_id_assoc]
  exact HomologySequence.δ_naturality (L.relativeSequencePull s)
    (L.relativeSequence_shortExact i) ((L.pullback b).relativeSequence_shortExact i')
      n (n + 1) rfl

end EtaleHomotopy.LocalSystem
