/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.LocalProperties.FinitePresentation
public import Mathlib.RingTheory.LocalProperties.Submodule
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Nyll.SchemeTheory.RingTheory.LinearAlgebra.ModuleKernelLocalization
public import StacksFrontier.RingTheory.LocalProperties.Projective

/-!
# Finite projective kernels from a principal open cover
-/

@[expose] public section

universe u

open TensorProduct

/-- Finite generation, projectivity, constant rank and containment in the image can be checked
on a principal cover after base change. -/
theorem Module.finite_projective_ker_baseChange_of_forall_exists_isUnit
    {R : Type u} [CommRing R] (A : Type u) [CommRing A] [Algebra R A]
    {C0 C1 F : Type u} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    [AddCommGroup F] [Module R F]
    (δ : C0 →ₗ[R] C1) (Θ : F →ₗ[R] C0) (r : ℕ)
    (hloc : ∀ 𝔮 : PrimeSpectrum A, ∃ g : R, algebraMap R A g ∉ 𝔮.asIdeal ∧
      ∀ (A' : Type u) [CommRing A'] [Algebra R A'], IsUnit (algebraMap R A' g) →
        Module.Finite A' (LinearMap.ker (δ.baseChange A')) ∧
        Module.Projective A' (LinearMap.ker (δ.baseChange A')) ∧
        (∀ 𝔮' : PrimeSpectrum A', Module.rankAtStalk (LinearMap.ker (δ.baseChange A')) 𝔮' = r) ∧
        LinearMap.ker (δ.baseChange A') ≤ LinearMap.range (Θ.baseChange A')) :
    Module.Finite A (LinearMap.ker (δ.baseChange A)) ∧
    Module.Projective A (LinearMap.ker (δ.baseChange A)) ∧
    (∀ 𝔮 : PrimeSpectrum A, Module.rankAtStalk (LinearMap.ker (δ.baseChange A)) 𝔮 = r) ∧
    LinearMap.ker (δ.baseChange A) ≤ LinearMap.range (Θ.baseChange A) := by
  classical
  -- Work only with the principal opens on which all four assertions hold.
  let good (g : R) : Prop := ∀ (S : Type u) [CommRing S] [Algebra R S],
    IsUnit (algebraMap R S g) →
    Module.Finite S (LinearMap.ker (δ.baseChange S)) ∧
    Module.Projective S (LinearMap.ker (δ.baseChange S)) ∧
    (∀ q : PrimeSpectrum S, Module.rankAtStalk (LinearMap.ker (δ.baseChange S)) q = r) ∧
    LinearMap.ker (δ.baseChange S) ≤ LinearMap.range (Θ.baseChange S)
  let U := algebraMap R A '' {g | good g}
  have cover : Ideal.span U = ⊤ := by
    by_contra ne
    obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal _ ne
    obtain ⟨g, hg, ok⟩ := hloc ⟨m, hm.isPrime⟩
    exact hg (le (Ideal.subset_span (show algebraMap R A g ∈ U from ⟨g, ok, rfl⟩)))
  obtain ⟨s, ins, span⟩ := (Ideal.span_eq_top_iff_finite U).mp cover
  let T := (s : Set A)
  have : Finite T := s.finite_toSet.to_subtype
  let S (i : T) := Localization.Away i.val
  let K := LinearMap.ker (δ.baseChange A)
  let H (i : T) := LinearMap.ker (δ.baseChange (S i))
  have localFacts (i : T) : Module.Finite (S i) (H i) ∧ Module.Projective (S i) (H i) ∧
      (∀ q : PrimeSpectrum (S i), Module.rankAtStalk (H i) q = r) ∧
      H i ≤ LinearMap.range (Θ.baseChange (S i)) := by
    obtain ⟨g, ok, eq⟩ := ins i.property
    apply (show good g from ok) (S i)
    rw [IsScalarTower.algebraMap_apply R A (S i), eq]
    exact IsLocalization.Away.algebraMap_isUnit i.val
  let j (i : T) (M : Type u) [AddCommGroup M] [Module R M] :=
    AlgebraTensorModule.rTensor R M (Algebra.linearMap A (S i))
  have loc (i : T) (M : Type u) [AddCommGroup M] [Module R M] :
      IsLocalizedModule (Submonoid.powers i.val) (j i M) := by
    unfold j
    infer_instance
  have square (i : T) {M N : Type u} [AddCommGroup M] [Module R M]
      [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) :
      (f.baseChange (S i)).restrictScalars A ∘ₗ j i M = j i N ∘ₗ f.baseChange A :=
    AlgebraTensorModule.ext fun _ _ => rfl
  let restrict (i : T) : K →ₗ[A] (H i).restrictScalars A :=
    LinearMap.kernelRestriction (j i C0) (j i C1) (δ.baseChange A)
      ((δ.baseChange (S i)).restrictScalars A) (square i δ)
  have compare (i : T) : IsLocalizedModule (Submonoid.powers i.val) (restrict i) :=
    LinearMap.isLocalizedModule_kernelRestriction _ _ _ _ _ (square i δ)
  have finite : Module.Finite A K :=
    Module.Finite.of_localizationSpan' (Rₚ := S) T span restrict
      (fun i => (localFacts i).1)
  have span' : Ideal.span (Set.range (Subtype.val : T → A)) = ⊤ := by
    rw [Subtype.range_coe_subtype]
    exact span
  let mods : ∀ i, Module (S i) ((H i).restrictScalars A) := fun i => (H i).module
  have towers (i : T) : IsScalarTower A (S i) ((H i).restrictScalars A) :=
    ⟨fun a b x => Subtype.ext (smul_assoc a b x.val)⟩
  have projective : Module.Projective A K :=
    @Module.projective_of_isLocalized_span_range A _ ↥K _ _ T _ (Subtype.val : T → A)
      span' S _ _ _ (fun i => ↥((H i).restrictScalars A)) _ _ mods towers restrict compare
      (fun i => by exact (localFacts i).2.1)
  refine ⟨finite, projective, ?_, ?_⟩
  · intro p
    have miss : ¬ T ⊆ p.asIdeal := by
      intro sub
      apply p.isPrime.ne_top
      exact top_unique (span.ge.trans (Ideal.span_le.mpr sub))
    obtain ⟨a, ha, out⟩ := Set.not_subset.mp miss
    let i : T := ⟨a, ha⟩
    have lift : p ∈ Set.range (PrimeSpectrum.comap (algebraMap A (S i))) := by
      rw [PrimeSpectrum.localization_away_comap_range (S i) i.val]
      exact (PrimeSpectrum.mem_basicOpen _ _).mpr out
    obtain ⟨q, rfl⟩ := lift
    have bc : IsBaseChange (S i) (restrict i) :=
      IsLocalizedModule.isBaseChange (Submonoid.powers i.val) (S i) (restrict i)
    exact (Module.rankAtStalk_isBaseChange (M := ↥K)
      (Mₛ := ↥((H i).restrictScalars A)) bc q).symm.trans ((localFacts i).2.2.1 q)
  · intro x hx
    apply Submodule.mem_of_isLocalized_span T span (fun i => S i ⊗[R] C0) (fun i => j i C0)
    intro i
    have hmap : (Θ.baseChange (S i)).restrictScalars A =
        IsLocalizedModule.map (Submonoid.powers i.val) (j i F) (j i C0) (Θ.baseChange A) := by
      apply IsLocalizedModule.linearMap_ext (S := Submonoid.powers i.val) (f := j i F) (j i C0)
      exact (square i Θ).trans (IsLocalizedModule.map_comp _ _ _ _).symm
    rw [← LinearMap.range_localizedMap_eq_localized₀_range (Submonoid.powers i.val)
      (j i F) (j i C0) (Θ.baseChange A), ← hmap, LinearMap.range_restrictScalars]
    exact (localFacts i).2.2.2 (restrict i ⟨x, hx⟩).property
