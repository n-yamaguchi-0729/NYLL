/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.Classes

/-!
# Functoriality on normalized representatives

The cohomology map of a cosimplicial map is computed by applying the
degreewise map to a normalized representative.
-/

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex AlgebraicTopology

universe u

namespace EtaleHomotopy.LocalSystem

variable {X Y : SSet.{u}} {L : LocalSystem X Ab.{u}} {M : LocalSystem Y Ab.{u}}
  (a : L.cosimplicial ⟶ M.cosimplicial) {n : ℕ}

/-- The map on the group of normalized cocycles. -/
def normalizedCocycleMap (n : ℕ) : L.normalizedCocycles n →+ M.normalizedCocycles n :=
  (((normalizedCochainsMap a).f n).hom.comp (L.normalizedCocycles n).subtype).codRestrict
    (M.normalizedCocycles n) fun z ↦
      (ConcreteCategory.congr_hom ((normalizedCochainsMap a).comm n (n + 1)) z.val).trans
        ((congrArg ((normalizedCochainsMap a).f (n + 1)) z.property).trans (map_zero _))

private theorem cycles_natural (z : L.normalizedCocycles n) :
    cyclesMap (normalizedCochainsMap a) n ((L.normalizedCyclesEquiv n).symm z) =
      (M.normalizedCyclesEquiv n).symm (normalizedCocycleMap a n z) := by
  apply (AddCommGrpCat.mono_iff_injective (M.normalizedCochains.iCycles n)).mp inferInstance
  exact (ConcreteCategory.congr_hom (cyclesMap_i (normalizedCochainsMap a) n)
    ((L.normalizedCyclesEquiv n).symm z)).trans
      ((congrArg ((normalizedCochainsMap a).f n) (L.iCycles_normalizedCyclesEquiv_symm z)).trans
        (M.iCycles_normalizedCyclesEquiv_symm (normalizedCocycleMap a n z)).symm)

/-- Pullback and coefficient change act on representatives by their
normalized cochain maps. -/
theorem normalizedClass_naturality (z : L.normalizedCocycles n) :
    homologyMap ((alternatingCofaceMapComplex _).map a) n (L.normalizedClass n z) =
      M.normalizedClass n (normalizedCocycleMap a n z) := by
  let p := L.normalizedCochains.homologyπ n
  let q := M.normalizedCochains.homologyπ n
  let c := (normalizedCohomologyIso M n).hom
  let x := (L.normalizedCyclesEquiv n).symm z
  have h := normalizedCohomologyIso_naturality a n
  have k := homologyπ_naturality (normalizedCochainsMap a) n
  exact (ConcreteCategory.congr_hom h.symm (p x)).trans
    ((congrArg c (ConcreteCategory.congr_hom k x)).trans
      (congrArg (q ≫ c) (cycles_natural a z)))

end EtaleHomotopy.LocalSystem
