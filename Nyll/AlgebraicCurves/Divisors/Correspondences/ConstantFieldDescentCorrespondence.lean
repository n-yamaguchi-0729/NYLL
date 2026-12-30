/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.FunctionFields.Constants.ConstantFieldDescentFinset
public import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteSimpleExtensions
import Nyll.AlgebraicCurves.FunctionFields.Extensions.FiniteAlongIsIntegral

/-!
# Descent of a finite family of correspondences

First choose generators in the common source. Include both images of each generator in
the target's descent data. Only then enlarge the constants to contain all coefficients.
-/

@[expose] public section

namespace AlgebraicCurves.Divisors.Proofs.Exists_constantFieldDescent_correspondence

open Polynomial IntermediateField
open _root_.AlgebraicCurve
open _root_.AlgebraicCurves.FunctionFields.Proofs.Exists_constantFieldDescent_finset

universe u v w x

namespace AlgebraicCurve.DescentCorrespondenceProof

theorem descent_abstract {k F : Type*} [Field k] [Field F] [Algebra k F]
    {x y : F} (hx : Transcendental k x) (J : Finset ℕ) (r s : ℕ → k[X])
    (hrel : ∑ j ∈ J, (aeval x (r j) / aeval x (s j)) * y ^ j = 0)
    (hne : ∃ j ∈ J, aeval x (r j) / aeval x (s j) ≠ 0) :
    ∃ x₀ y₀ : k⟮x, y⟯, (x₀ : F) = x ∧ (y₀ : F) = y ∧ Transcendental k x₀ ∧
      FiniteDimensional k⟮x₀⟯ k⟮x, y⟯ ∧ k⟮x₀, y₀⟯ = ⊤ := by
  obtain ⟨u, hu, htr, hdim⟩ := W7XDesc.descent_abstract hx J r s hrel hne
  let v : k⟮x, y⟯ := ⟨y, subset_adjoin k _ (Set.mem_insert_of_mem x (Set.mem_singleton y))⟩
  refine ⟨u, v, hu, rfl, htr, hdim, ?_⟩
  apply IntermediateField.lift_injective
  have hv : (v : F) = y := rfl
  rw [lift_adjoin, lift_top, Set.image_insert_eq, Set.image_singleton, hu, hv]

variable {k F F' : Type*} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

/-- Restrict a map to a specified pair of intermediate fields. -/
noncomputable def restrictHom {k₀ : Type*} [Field k₀] [Algebra k₀ k] [Algebra k₀ F] [Algebra k₀ F']
    [IsScalarTower k₀ k F] [IsScalarTower k₀ k F']
    (σ : F →ₐ[k] F') (M : IntermediateField k₀ F) (N : IntermediateField k₀ F')
    (h : ∀ z ∈ M, σ z ∈ N) : M →ₐ[k₀] N :=
  ((σ.restrictScalars k₀).comp M.val).codRestrict N.toSubalgebra (fun z => h z z.property)

@[scoped simp] theorem coe_restrictHom {k₀ : Type*} [Field k₀] [Algebra k₀ k] [Algebra k₀ F]
    [Algebra k₀ F'] [IsScalarTower k₀ k F] [IsScalarTower k₀ k F']
    (σ : F →ₐ[k] F') (M : IntermediateField k₀ F) (N : IntermediateField k₀ F')
    (h : ∀ z ∈ M, σ z ∈ N) (z : M) : ((restrictHom σ M N h z : N) : F') = σ (z : F) := rfl

private theorem maps_adjoin {k₀ : Type*} [Field k₀] [Algebra k₀ k] [Algebra k₀ F]
    [Algebra k₀ F'] [IsScalarTower k₀ k F] [IsScalarTower k₀ k F']
    (f : F →ₐ[k] F') {G : Set F} {H : Set F'} (h : f '' G ⊆ H) :
    ∀ z ∈ IntermediateField.adjoin k₀ G, f z ∈ IntermediateField.adjoin k₀ H := by
  have le : IntermediateField.adjoin k₀ G ≤
      (IntermediateField.adjoin k₀ H).comap (f.restrictScalars k₀) :=
    adjoin_le_iff.mpr fun z hz => subset_adjoin k₀ _ (h ⟨z, hz, rfl⟩)
  exact fun _ hz => le hz

end AlgebraicCurve.DescentCorrespondenceProof

open AlgebraicCurve.DescentCorrespondenceProof in
theorem _root_.AlgebraicCurve.exists_constantFieldDescent_correspondence
    (K : Type u) (F : Type v) [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [CharZero K]
    [IsCurveOver K F]
    (hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F)
    {ι : Type w} [Finite ι] (F' : ι → Type x) [∀ i, Field (F' i)] [∀ i, Algebra K (F' i)]
    (φ ψ : ∀ i, F →ₐ[K] F' i)
    (hfin : ∀ i, FiniteAlong K (ψ i)) :
    ∃ (K₀ : Type u) (F₀ : Type v) (F'₀ : ι → Type x)
      (_ : Field K₀) (_ : Field F₀) (_ : ∀ i, Field (F'₀ i))
      (_ : Algebra K₀ K) (_ : Algebra K₀ ℂ) (_ : IsAlgClosed K₀) (_ : Countable K₀)
      (_ : Algebra K₀ F₀) (_ : Algebra F₀ F) (_ : Algebra K₀ F)
      (_ : IsScalarTower K₀ K F) (_ : IsScalarTower K₀ F₀ F) (_ : IsCurveOver K₀ F₀)
      (_ : ∀ i, Algebra K₀ (F'₀ i)) (_ : ∀ i, Algebra (F'₀ i) (F' i)) (_ : ∀ i, Algebra K₀ (F' i))
      (_ : ∀ i, IsScalarTower K₀ K (F' i)) (_ : ∀ i, IsScalarTower K₀ (F'₀ i) (F' i))
      (_ : ∀ i, IsCurveOver K₀ (F'₀ i))
      (φ₀ ψ₀ : ∀ i, F₀ →ₐ[K₀] F'₀ i),
      (∃ x : F₀, Transcendental K₀ x ∧
        FiniteDimensional (IntermediateField.adjoin K₀ ({x} : Set F₀)) F₀) ∧
      IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤ ∧
      (∀ i, ∃ x : F'₀ i, Transcendental K₀ x ∧
        FiniteDimensional (IntermediateField.adjoin K₀ ({x} : Set (F'₀ i))) (F'₀ i)) ∧
      (∀ i, IntermediateField.adjoin K (Set.range (algebraMap (F'₀ i) (F' i))) = ⊤) ∧
      (∀ i (f : F₀), φ i (algebraMap F₀ F f) = algebraMap (F'₀ i) (F' i) (φ₀ i f)) ∧
      (∀ i (f : F₀), ψ i (algebraMap F₀ F f) = algebraMap (F'₀ i) (F' i) (ψ₀ i f)) ∧
      (∀ i, FiniteAlong K₀ (φ₀ i)) ∧ (∀ i, FiniteAlong K₀ (ψ₀ i)) := by
  classical
  obtain ⟨t, ht, htfin⟩ := hfg
  obtain ⟨G, C, -, hg, hc, source⟩ := W7XDesc.exists_model_data ht htfin ∅ Set.finite_empty
  let images (i : ι) := φ i '' G ∪ ψ i '' G
  have targets := fun i => W7XDesc.exists_model_data
    (fg_of_finiteAlong (ψ i) (hfin i) ht htfin).1
    (fg_of_finiteAlong (ψ i) (hfin i) ht htfin).2
    (images i) ((hg.image (φ i)).union (hg.image (ψ i)))
  choose H D hi _hfinite hd target using targets
  have hcount : (C ∪ ⋃ i, D i).Countable := hc.union (Set.countable_iUnion hd)
  obtain ⟨L, k, hk, hkc, hsub⟩ := W7XDesc.countable_constants K _ hcount
  have : PerfectField k := PerfectField.ofCharZero
  let M := IntermediateField.adjoin k G
  let N (i : ι) := IntermediateField.adjoin k (H i)
  obtain ⟨⟨u, hu, hdim⟩, hgen⟩ := source L k fun _ hz => hsub (Set.mem_union_left _ hz)
  have model := fun i => target i L k fun _ hz =>
    hsub (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i, hz⟩))
  let f (i : ι) : M →ₐ[k] N i := restrictHom (φ i) M (N i)
    (maps_adjoin (k₀ := k) (φ i) fun _ hz => hi i (Set.mem_union_left _ hz))
  let g (i : ι) : M →ₐ[k] N i := restrictHom (ψ i) M (N i)
    (maps_adjoin (k₀ := k) (ψ i) fun _ hz => hi i (Set.mem_union_right _ hz))
  have curves (i : ι) : IsCurveOver k (N i) := by
    obtain ⟨v, hv, hfd⟩ := (model i).1
    exact isCurveOver_of_transcendental_of_perfectField hv hfd
  obtain ⟨e⟩ := W7XDesc.nonempty_ringHom_complex k
  exact ⟨k, M, fun i => N i, inferInstance, inferInstance, inferInstance, inferInstance,
    e.toAlgebra, hk, hkc, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, isCurveOver_of_transcendental_of_perfectField hu hdim,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, curves, f, g,
    ⟨u, hu, hdim⟩, hgen, fun i => (model i).1, fun i => (model i).2, fun _ _ => rfl,
    fun _ _ => rfl, fun i => finiteAlong_of_functionField (f i) hu (model i).1,
    fun i => finiteAlong_of_functionField (g i) hu (model i).1⟩

end AlgebraicCurves.Divisors.Proofs.Exists_constantFieldDescent_correspondence
