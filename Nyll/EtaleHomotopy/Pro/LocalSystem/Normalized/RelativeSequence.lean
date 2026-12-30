/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.Relative
public import Nyll.EtaleHomotopy.Pro.LocalSystem.Marked.Operations
public import Mathlib.Algebra.Homology.HomologySequence

/-!
# The cohomology sequence of a simplicial pair

The normalized short exact sequence yields the long exact sequence with
the usual local cohomology groups and their actual pullback maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex

universe u

namespace EtaleHomotopy.LocalSystem

variable {A X : SSet.{u}} (L : LocalSystem X Ab.{u}) (i : A ⟶ X) (n : ℕ)

/-- Forget that a relative cocycle vanishes on the subcomplex. -/
def relativeToAbsolute : L.relativeCohomology i n ⟶ L.cohomology n :=
  homologyMap (L.relativeι i) n ≫ (L.normalizedCohomologyIso n).hom

@[reassoc]
theorem relativeToAbsolute_pullCohomology :
    L.relativeToAbsolute i n ≫ L.pullCohomology n i = 0 := by
  unfold relativeToAbsolute
  erw [Category.assoc]
  erw [← normalizedCohomologyIso_naturality (L.pull i) n, ← Category.assoc,
    ← homologyMap_comp, (L.relativeSequence i).zero, homologyMap_zero, Limits.zero_comp]

variable [Mono i]

/-- Connecting map for a pair with local coefficients. -/
def relativeδ :
    (L.pullback i).cohomology n ⟶ L.relativeCohomology i (n + 1) :=
  ((L.pullback i).normalizedCohomologyIso n).inv ≫
    (L.relativeSequence_shortExact i).δ n (n + 1) rfl

@[reassoc]
theorem relativeδ_relativeToAbsolute :
    L.relativeδ i n ≫ L.relativeToAbsolute i (n + 1) = 0 := by
  unfold relativeδ relativeToAbsolute
  erw [Category.assoc, ← Category.assoc _ (homologyMap _ _)]
  erw [(L.relativeSequence_shortExact i).δ_comp n (n + 1) rfl,
    Limits.zero_comp, Limits.comp_zero]

@[reassoc]
theorem pullCohomology_relativeδ :
    L.pullCohomology n i ≫ L.relativeδ i n = 0 := by
  apply (cancel_epi (L.normalizedCohomologyIso n).hom).mp
  unfold relativeδ
  erw [← Category.assoc, ← normalizedCohomologyIso_naturality (L.pull i) n,
    Category.assoc, Iso.hom_inv_id_assoc, Limits.comp_zero]
  exact (L.relativeSequence_shortExact i).comp_δ n (n + 1) rfl

/-- Exactness at the relative cohomology group. -/
theorem relative_exact₁ :
    (ShortComplex.mk _ _ (L.relativeδ_relativeToAbsolute i n)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    ((L.relativeSequence_shortExact i).homology_exact₁ n (n + 1) rfl)
  refine ShortComplex.isoMk ((L.pullback i).normalizedCohomologyIso n) (Iso.refl _)
    (L.normalizedCohomologyIso (n + 1)) ?_ ?_
  · change _ ≫ L.relativeδ i n = _ ≫ 𝟙 _
    unfold relativeδ
    erw [Iso.hom_inv_id_assoc, Category.comp_id]
  · change 𝟙 _ ≫ L.relativeToAbsolute i (n + 1) = _
    rw [Category.id_comp]
    rfl

/-- Exactness at the cohomology of the ambient simplicial set. -/
theorem relative_exact₂ :
    (ShortComplex.mk _ _ (L.relativeToAbsolute_pullCohomology i n)).Exact := by
  refine ShortComplex.exact_of_iso ?_ ((L.relativeSequence_shortExact i).homology_exact₂ n)
  refine ShortComplex.isoMk (Iso.refl _) (L.normalizedCohomologyIso n)
    ((L.pullback i).normalizedCohomologyIso n) ?_
    (normalizedCohomologyIso_naturality (L.pull i) n).symm
  change 𝟙 _ ≫ L.relativeToAbsolute i n = _
  rw [Category.id_comp]
  rfl

/-- Exactness at the cohomology of the subcomplex. -/
theorem relative_exact₃ :
    (ShortComplex.mk _ _ (L.pullCohomology_relativeδ i n)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    ((L.relativeSequence_shortExact i).homology_exact₃ n (n + 1) rfl)
  refine ShortComplex.isoMk (L.normalizedCohomologyIso n)
    ((L.pullback i).normalizedCohomologyIso n) (Iso.refl _)
    (normalizedCohomologyIso_naturality (L.pull i) n).symm ?_
  change _ ≫ L.relativeδ i n = _ ≫ 𝟙 _
  unfold relativeδ
  erw [Iso.hom_inv_id_assoc, Category.comp_id]

end EtaleHomotopy.LocalSystem
