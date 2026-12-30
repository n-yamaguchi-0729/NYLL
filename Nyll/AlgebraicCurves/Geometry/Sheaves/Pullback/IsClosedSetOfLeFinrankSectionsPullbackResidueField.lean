/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Mathlib.RingTheory.Spectrum.Prime.Module
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.SchemeTheory.Cohomology.Sheaves.CoherentBaseChange
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.BaseChange.TwoTermComplexKerMapBaseChangeBijectiveModules
public import Nyll.AlgebraicCurves.Cohomology.Cech.Comparison.BaseChangeEquiv
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.DZeroModulesEqZeroIffUnique
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Vanishing.SectionsTopEquivH0Modules
public import StacksFrontier.RingTheory.Rig.RigEtaleLocus

import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.TwoTermComplexSectionsEquivBaseChange
import Nyll.AlgebraicCurves.Cohomology.Cech.BaseChange.CoherentBaseChangeFibreH0FamilyIsClosedSetOfLeH0

/-! # Upper semicontinuity of the dimension of sections on residue fibres -/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

theorem isClosed_setOf_le_finrank_sections_pullback_residueField
    {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    [IsProper f] [Flat f] (M : X.Modules)
    (htriv : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit
        U.toScheme.ringCatSheaf))
    (n : ℕ) :
    IsClosed {𝔭 : PrimeSpectrum R |
      let := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField))
        ((Scheme.Modules.pullback
          (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R
            𝔭.asIdeal.ResidueField))).obj M) ⊤
      n ≤ Module.finrank 𝔭.asIdeal.ResidueField
        Γ((Scheme.Modules.pullback
          (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R
            𝔭.asIdeal.ResidueField))).obj M, ⊤)} := by
  obtain ⟨G, _, fibre, _⟩ :=
    exists_twoTermComplex_sectionsEquiv_forall_baseChange f M htriv
  convert G.isClosed_le_fibreH0 n using 1
  apply Set.ext
  intro p
  let := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
    (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R p.asIdeal.ResidueField))
    ((Scheme.Modules.pullback (Limits.pullback.fst f
      (Scheme.TwoAffineOpenCover.specMap R p.asIdeal.ResidueField))).obj M) ⊤
  exact iff_of_eq (congrArg (fun r => n ≤ r) (fibre p.asIdeal.ResidueField).finrank_eq)

end AlgebraicGeometry.Scheme.Modules
