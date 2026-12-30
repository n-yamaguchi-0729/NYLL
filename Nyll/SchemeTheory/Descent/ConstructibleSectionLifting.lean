/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Descent.ConstructibleGenericOpen
public import Nyll.SchemeTheory.Morphisms.ClosedImmersionLift
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Lifting field-valued points near the generic fibre -/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.Hom

/-- For a finite collection of sections of a separated morphism, covering the
underlying generic fibre ensures that all field-valued points of nearby
fibres come by pulling back these very sections. -/
theorem exists_generic_open_fieldPoints_are_sections
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFinitePresentation f] [QuasiCompact f] [IsSeparated f]
    [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
    {ι : Type v} [Finite ι] (s : ι → (Y ⟶ X))
    [∀ i, LocallyOfFinitePresentation (s i)] [∀ i, QuasiCompact (s i)]
    (hs : ∀ i, s i ≫ f = 𝟙 Y)
    {η : Y} (hη : IsGenericPoint η (Set.univ : Set Y))
    (hcover : ∀ x : X, f x = η → ∃ i, x ∈ Set.range (s i)) :
    ∃ U : Y.Opens, η ∈ U ∧
      ∀ (k : Type u) [Field k] (p : Spec (.of k) ⟶ X),
        f (p (⊥ : PrimeSpectrum k)) ∈ U →
        ∃ i, p = (p ≫ f) ≫ s i := by
  obtain ⟨U, hηU, hU⟩ := f.exists_generic_open_covered_by_ranges s hη hcover
  refine ⟨U, hηU, fun k _ p hp => ?_⟩
  obtain ⟨i, hi⟩ := hU (p (⊥ : PrimeSpectrum k)) hp
  have hclosed : IsClosedImmersion (s i) := by
    let g : Y ⟶ Limits.pullback (s i ≫ f) f :=
      Limits.pullback.lift (𝟙 Y) (s i) (Category.id_comp (s i ≫ f))
    let : IsClosedImmersion g := inferInstance
    let : IsIso (s i ≫ f) := (hs i).symm ▸ (inferInstance : IsIso (𝟙 Y))
    have hg : g ≫ Limits.pullback.snd (s i ≫ f) f = s i := Limits.pullback.lift_snd _ _ _
    rw [← hg]
    infer_instance
  let : IsClosedImmersion (s i) := hclosed
  have hrange : Set.range p ⊆ Set.range (s i) := by
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z (⊥ : PrimeSpectrum k)]
    exact hi
  obtain ⟨g, hg⟩ := IsClosedImmersion.exists_lift_of_isReduced_of_range_subset (s i) p hrange
  refine ⟨i, hg.symm.trans ?_⟩
  have hgf : g = p ≫ f := by rw [← hg, Category.assoc, hs i, Category.comp_id]
  rw [hgf]

end AlgebraicGeometry.Scheme.Hom
