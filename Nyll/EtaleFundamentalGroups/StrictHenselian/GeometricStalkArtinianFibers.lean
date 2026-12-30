/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkGeometricFibers
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkNoetherian
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Artinian.Ring
import StacksFrontier.RingTheory.Etale.IndEtaleFibres

/-!
# Reduced Artinian fibers of the actual Noetherian henselization

Ind-étaleness gives reduced, zero-dimensional field fibers. For the
residue field of an original prime, the Stacks fiber theorem supplies
Noetherianity from the Noetherian stalk.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace EtaleFundamentalGroups.StrictHenselian

universe u

/-- The native residue-field fiber of the actual geometric stalk over a
Noetherian local base is a reduced Artinian ring. -/
theorem geometricStalk_residueFiber_reduced_and_artinian
    {R Ω : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [Field Ω] (φ : R →+* Ω) [IsLocalHom φ] (p : Ideal R) [p.IsPrime] :
    let H := geometricStalk (Spec.map (CommRingCat.ofHom φ))
    let : Algebra R H := (geometricStalkStructureMap φ).toAlgebra
    IsReduced (p.ResidueField ⊗[R] H) ∧ IsArtinianRing (p.ResidueField ⊗[R] H) := by
  intro H actualStructureAlgebra
  have : IsNoetherianRing H := geometricStalk_isNoetherianRing φ
  have : IsNoetherianRing (p.ResidueField ⊗[R] H) := Ideal.isNoetherianRing_fiber p H
  obtain ⟨hred, hdim⟩ := StacksDraft.fiber_reduced_and_krullDimLE_zero
    (StacksDraft.indEtale_iff.mpr (geometricStalk_ind_etale φ)) p
  have : Ring.KrullDimLE 0 (p.ResidueField ⊗[R] H) := hdim
  exact ⟨hred, IsNoetherianRing.isArtinianRing_of_krullDimLE_zero⟩

end EtaleFundamentalGroups.StrictHenselian
