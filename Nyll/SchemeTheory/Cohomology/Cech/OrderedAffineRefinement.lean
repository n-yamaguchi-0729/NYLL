/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.Data.Fin.VecNotation
import StacksFrontier.AlgebraicGeometry.AffineCover.FiniteRefinement

/-!
# Simultaneous refinement of ordered affine covers

Apply the Stacks finite affine refinement to the open cover indexed by all
choices of one chart per map. A finite affine cover already gives compactness
for the two-map and pullback applications.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.OrderedAffineCover

private theorem compact {Y : Scheme.{u}} (C : Y.OrderedAffineCover) : CompactSpace Y := by
  constructor
  change IsCompact ((⊤ : Y.Opens) : Set Y)
  rw [← C.iSup_eq_top, Opens.coe_iSup]
  exact isCompact_iUnion fun i => (C.isAffineOpen i).isCompact

/-- Order the finite affine refinement of an arbitrary open covering family. -/
theorem exists_refining_opens {Y : Scheme.{u}} [CompactSpace Y] {ι : Type*} (D : ι → Y.Opens)
    (cover : (⨆ i, D i) = ⊤) :
    ∃ (W : Y.OrderedAffineCover) (r : W.ι → ι), ∀ i, W.U i ≤ D (r i) := by
  classical
  obtain ⟨I, finite, V, r, affine, sub, total⟩ :=
    exists_finite_affine_subcover D (coversTop_of_iSup_eq_top D cover)
  let W : Y.OrderedAffineCover :=
    { ι := I
      instFintype := finite
      instLinearOrder := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
      U := V
      isAffineOpen := affine
      iSup_eq_top := total }
  exact ⟨W, r, sub⟩

theorem exists_forall_le_preimage_of_compactSpace
    {Y : Scheme.{u}} [CompactSpace Y] {n : ℕ} (X : Fin n → Scheme.{u}) (h : ∀ j, Y ⟶ X j)
    (𝒰 : ∀ j, (X j).OrderedAffineCover) :
    ∃ (𝒲 : Y.OrderedAffineCover) (lam : ∀ j, 𝒲.ι → (𝒰 j).ι),
      ∀ (j : Fin n) (w : 𝒲.ι), 𝒲.U w ≤ (h j) ⁻¹ᵁ (𝒰 j).U (lam j w) := by
  classical
  let D (a : ∀ j, (𝒰 j).ι) : Y.Opens := ⨅ j, h j ⁻¹ᵁ (𝒰 j).U (a j)
  have cover : (⨆ a, D a) = ⊤ := by
    refine top_le_iff.mp fun y _ => ?_
    have hit (j : Fin n) : ∃ i, h j y ∈ (𝒰 j).U i :=
      Opens.mem_iSup.mp (show h j y ∈ ⨆ i, (𝒰 j).U i by rw [(𝒰 j).iSup_eq_top]; trivial)
    choose a ha using hit
    refine Opens.mem_iSup.mpr ⟨a, ?_⟩
    change y ∈ ((⨅ j, h j ⁻¹ᵁ (𝒰 j).U (a j) : Y.Opens) : Set Y)
    rw [Opens.coe_iInf, Set.mem_iInter]
    exact ha
  obtain ⟨W, r, sub⟩ := exists_refining_opens D cover
  exact ⟨W, fun j i => r i j, fun j i => (sub i).trans
    (iInf_le (fun m => h m ⁻¹ᵁ (𝒰 m).U (r i m)) j)⟩

theorem exists_refinement_preimage_preimage_of_isSeparated
    {R : Type} [CommRing R] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of R)) [IsSeparated f]
    (𝒦 : X.OrderedAffineCover) (h₁ h₂ : X ⟶ X) [IsAffineHom h₁] [IsAffineHom h₂] :
    ∃ (𝒲 : X.OrderedAffineCover) (lam₁ lam₂ : 𝒲.ι → 𝒦.ι),
      (∀ w, 𝒲.U w ≤ h₁ ⁻¹ᵁ 𝒦.U (lam₁ w)) ∧ (∀ w, 𝒲.U w ≤ h₂ ⁻¹ᵁ 𝒦.U (lam₂ w)) := by
  have : CompactSpace X := compact 𝒦
  obtain ⟨C, r, hr⟩ := exists_forall_le_preimage_of_compactSpace
    (n := 2) (Y := X) (fun _ => X) ![h₁, h₂] (fun _ => 𝒦)
  exact ⟨C, r 0, r 1, hr 0, hr 1⟩

theorem exists_refinement_pullback_fst_snd_of_isSeparated
    {R : Type u} [CommRing R] {A : Scheme.{u}} (f : A ⟶ Spec (CommRingCat.of R)) [IsSeparated f]
    (𝒦 : A.OrderedAffineCover) (μ : pullback f f ⟶ A) (_hμ : μ ≫ f = pullback.fst f f ≫ f) :
    ∃ (𝒲 : (pullback f f).OrderedAffineCover) (lam₁ lam₂ lam₃ : 𝒲.ι → 𝒦.ι),
      (∀ w, 𝒲.U w ≤ pullback.fst f f ⁻¹ᵁ 𝒦.U (lam₁ w)) ∧
      (∀ w, 𝒲.U w ≤ pullback.snd f f ⁻¹ᵁ 𝒦.U (lam₂ w)) ∧
      (∀ w, 𝒲.U w ≤ μ ⁻¹ᵁ 𝒦.U (lam₃ w)) := by
  have : CompactSpace A := compact 𝒦
  have : QuasiCompact f := quasiCompact_of_compactSpace f
  have : CompactSpace ↥(Limits.pullback f f) :=
    QuasiCompact.compactSpace_of_compactSpace (pullback.fst f f)
  obtain ⟨C, r, hr⟩ := exists_forall_le_preimage_of_compactSpace
    (n := 3) (Y := pullback f f) (fun _ => A)
    ![pullback.fst f f, pullback.snd f f, μ] (fun _ => 𝒦)
  exact ⟨C, r 0, r 1, r 2, hr 0, hr 1, hr 2⟩

end AlgebraicGeometry.Scheme.OrderedAffineCover
