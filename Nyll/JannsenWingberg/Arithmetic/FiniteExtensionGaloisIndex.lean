/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.GaloisCohomology.Topology.FiniteExtensionGalois
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Dimension.Finite

/-! # The index of scalar restriction in the same ambient Galois extension -/

public section

namespace JannsenWingberg

universe u v w

/-- The literal restriction-of-scalars image has index equal to the degree
of the original finite extension. Both the original algebra and its embedding
into Ω are retained; the finite extension need not be normal. -/
theorem finiteExtension_restrictScalars_index
    (F : Type u) (K : Type v) (Ω : Type w)
    [Field F] [Field K] [Field Ω]
    [Algebra F K] [Algebra F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
    [FiniteDimensional F K] [IsGalois F Ω] :
    (AlgEquiv.restrictScalarsHom F : Gal(Ω/K) →* Gal(Ω/F)).range.index =
        Module.finrank F K ∧
      (AlgEquiv.restrictScalarsHom F : Gal(Ω/K) →* Gal(Ω/F)).range.FiniteIndex := by
  let f : K →ₐ[F] Ω := IsScalarTower.toAlgHom F K Ω
  have hIndex : (AlgEquiv.restrictScalarsHom F : Gal(Ω/K) →* Gal(Ω/F)).range.index =
      Module.finrank F K := by
    rw [GaloisCohomology.galoisRestrictScalars_range F K Ω]
    exact (IntermediateField.finrank_eq_fixingSubgroup_index (F := F) Ω f.fieldRange).symm.trans
      f.equivFieldRange.toLinearEquiv.finrank_eq.symm
  refine ⟨hIndex, ⟨?_⟩⟩
  rw [hIndex]
  exact (Module.finrank_pos (R := F) (M := K)).ne'

end JannsenWingberg
