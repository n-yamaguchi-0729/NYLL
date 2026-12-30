/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.RelativeExtension
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.CylinderPair
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Realization

/-!
# Relative acyclicity of the cylinder with one end

The cylinder and the union of its side and initial end both retract to
the base. Restriction between them therefore induces isomorphisms for
every local system pulled back from the base.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open MonoidalCategory SemiCartesianMonoidalCategory
open scoped Simplicial

universe u

namespace EtaleHomotopy.LocalSystem

open RelativeCylinder

variable {A X : SSet.{u}} (L : LocalSystem X Ab.{u}) (i : A ⟶ X)

/-- At degree zero only injectivity of restriction is needed for relative vanishing. -/
theorem isZero_relativeCohomology_zero_of_mono [Mono (L.pullCohomology 0 i)] :
    IsZero (L.relativeCohomology i 0) := by
  have : Mono ((L.relativeι i).f 0) :=
    (AddCommGrpCat.mono_iff_injective _).mpr fun _ _ h ↦ Subtype.ext h
  have := mono_homologyMap_of_mono_of_not_rel (L.relativeι i) 0 fun k ↦
    show k + 1 ≠ 0 from Nat.succ_ne_zero k
  change IsZero ((L.relativeCochains i).homology 0)
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_mono (homologyMap (L.relativeι i) 0)).mp
  apply (cancel_mono (L.normalizedCohomologyIso 0).hom).mp
  apply (cancel_mono (L.pullCohomology 0 i)).mp
  erw [Category.id_comp, zero_comp, zero_comp, zero_comp]
  exact L.relativeToAbsolute_pullCohomology i 0

theorem isIso_pullCohomology_near (n : ℕ) :
    IsIso ((L.pullback (fst X Δ[1])).pullCohomology n (near i).ι) := by
  have hp := isIso_pullCohomology_of_weakEquivalence n _ (simplicialWeakEquivalence_cylinder X) L
  have h := isIso_pullCohomology_of_weakEquivalence n _ (nearProjection_weakEquivalence i) L
  unfold nearProjection at h
  rw [pullCohomology_comp] at h
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ (L.pullCohomology n (fst X Δ[1]))
    ((L.pullback (fst X Δ[1])).pullCohomology n (near i).ι) hp h

/-- Acyclicity with coefficients pulled back from the base. -/
theorem isZero_relativeNear (n : ℕ) :
    IsZero ((L.pullback (fst X Δ[1])).relativeCohomology (near i).ι n) := by
  cases n with
  | zero =>
    have := L.isIso_pullCohomology_near i 0
    exact (L.pullback (fst X Δ[1])).isZero_relativeCohomology_zero_of_mono (near i).ι
  | succ n =>
    have := L.isIso_pullCohomology_near i n
    have := L.isIso_pullCohomology_near i (n + 1)
    exact (L.pullback (fst X Δ[1])).isZero_relativeCohomology_of_epi_of_mono (near i).ι n

end EtaleHomotopy.LocalSystem
