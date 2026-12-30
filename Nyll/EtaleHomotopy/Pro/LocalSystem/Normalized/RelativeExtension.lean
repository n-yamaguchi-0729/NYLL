/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleHomotopy.Pro.LocalSystem.Normalized.RelativeSequence

/-!
# Extending a normalized cocycle on a subcomplex

The vanishing of the connecting class is equivalent to extension with
the specified restriction on the nose. To correct a restriction up to
cohomology, extend the cochain witnessing that equality of classes.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace EtaleHomotopy.LocalSystem

variable {A X : SSet.{u}} (L : LocalSystem X Ab.{u}) (i : A ⟶ X) [Mono i] {n : ℕ}

/-- The obstruction to extending an actual cocycle on a simplicial subset. -/
theorem relativeδ_normalizedClass_eq_zero_iff (z : (L.pullback i).normalizedCocycles n) :
    L.relativeδ i n ((L.pullback i).normalizedClass n z) = 0 ↔
      ∃ u : L.normalizedCocycles n, normalizedCocycleMap (L.pull i) n u = z := by
  let M := L.pullback i
  let C := L.normalizedCochains
  let S := ShortComplex.mk _ _ (L.pullCohomology_relativeδ i n)
  refine (S.ab_exact_iff_function_exact.mp (L.relative_exact₃ i n) (M.normalizedClass n z)).trans ?_
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨u, rfl⟩ := L.normalizedClass_surjective n x
    have ht := (normalizedClass_naturality (L.pull i) u).symm.trans hx
    obtain ⟨w, hw⟩ := (M.normalizedClass_eq_iff _ _).mp ht
    obtain ⟨v, hv⟩ := L.restrictNormalized_surjective i (n - 1) w
    let t : L.normalizedCocycles n := ⟨C.d (n - 1) n v,
      ConcreteCategory.congr_hom (C.d_comp_d (n - 1) n (n + 1)) v⟩
    have e : (L.restrictNormalized i).f n t.val =
        (normalizedCocycleMap (L.pull i) n u).val - z.val :=
      (ConcreteCategory.congr_hom ((L.restrictNormalized i).comm (n - 1) n) v).symm.trans
        ((congrArg (M.normalizedCochains.d (n - 1) n) hv).trans hw)
    refine ⟨u - t, Subtype.ext ?_⟩
    change (L.restrictNormalized i).f n (u.val - t.val) = z.val
    rw [map_sub, e]
    exact sub_sub_cancel _ _
  · rintro ⟨u, rfl⟩
    exact ⟨L.normalizedClass n u, normalizedClass_naturality (L.pull i) u⟩

/-- Surjectivity in one degree and injectivity in the next annihilate
relative cohomology in the higher degree. -/
theorem isZero_relativeCohomology_of_epi_of_mono (n : ℕ)
    [Epi (L.pullCohomology n i)] [Mono (L.pullCohomology (n + 1) i)] :
    IsZero (L.relativeCohomology i (n + 1)) := by
  have h : L.relativeδ i n = 0 := (cancel_epi (L.pullCohomology n i)).mp
    ((L.pullCohomology_relativeδ i n).trans (comp_zero.symm))
  have g : L.relativeToAbsolute i (n + 1) = 0 := (cancel_mono (L.pullCohomology (n + 1) i)).mp
    ((L.relativeToAbsolute_pullCohomology i (n + 1)).trans (zero_comp.symm))
  exact (L.relative_exact₁ i n).isZero_X₂ h g

end EtaleHomotopy.LocalSystem
