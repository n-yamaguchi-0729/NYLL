/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Modules.Functoriality.FlatSectionsBaseChange
public import Nyll.SchemeTheory.Modules.Frames.SpanningFrameDescent
public import Nyll.SchemeTheory.Modules.Frames.ProjectivePresentationFromFrames
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationBaseChange
public import Nyll.SchemeTheory.Modules.ProjectivePresentation.ProjectivePresentationIso
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-! # Descent of a finite generating family of sections -/

@[expose] public section

universe u

open CategoryTheory
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Modules

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Finite families in a scalar extension use a common finite set of
original vectors. A zero vector keeps the presentation nonempty even
if the entire family vanishes. -/
private theorem commonGenerators {S A V W I : Type*} [CommRing S] [CommRing A]
    [Algebra S A] [AddCommGroup V] [Module S V] [AddCommGroup W] [Module A W]
    [Finite I] (b : A ⊗[S] V ≃ₗ[A] W) (w : I → W) :
    ∃ (n : ℕ) (s : Fin (n + 1) → V), ∀ i, ∃ c : Fin (n + 1) → A,
      w i = ∑ j, c j • b (1 ⊗ₜ[S] s j) := by
  classical
  let := Fintype.ofFinite I
  choose t ht using fun i => TensorProduct.exists_finset (b.symm (w i))
  let support := Finset.univ.biUnion (fun i => (t i).image Prod.snd)
  let idx := Fintype.equivFin ↥support
  let s : Fin (Fintype.card ↥support + 1) → V :=
    Fin.cons 0 (fun j => (idx.symm j).val)
  let family (j : Fin (Fintype.card ↥support + 1)) := b (1 ⊗ₜ[S] s j)
  refine ⟨_, s, ?_⟩
  intro i
  have inside : w i ∈ Submodule.span A (Set.range family) := by
    rw [← b.apply_symm_apply (w i), ht i, map_sum]
    refine Submodule.sum_mem _ fun z hz => ?_
    have mem : z.2 ∈ support := Finset.mem_biUnion.mpr
      ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem Prod.snd hz⟩
    have generator : b (1 ⊗ₜ[S] z.2) ∈ Set.range family := by
      refine ⟨(idx ⟨z.2, mem⟩).succ, ?_⟩
      simp only [family, s, Fin.cons_succ, Equiv.symm_apply_apply]
    have mul : z.1 • ((1 : A) ⊗ₜ[S] z.2) = z.1 ⊗ₜ[S] z.2 := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [← mul, b.map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span generator)
  obtain ⟨c, eq⟩ := (Submodule.mem_span_range_iff_exists_fun A).mp inside
  exact ⟨c, eq.symm⟩

theorem exists_projPresentation_isPullback_toProj_of_faithfullyFlat
    {S : Type u} [CommRing S] (S' : Type u) [CommRing S'] [Algebra S S'] [Module.FaithfullyFlat S
      S']
    {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of S)) [QuasiCompact f] [IsSeparated f]
    (f' : X' ⟶ Spec (CommRingCat.of S')) (c : X' ⟶ X)
    (hc : IsPullback c f' f (Spec.map (CommRingCat.ofHom (algebraMap S S'))))
    (L : X.Modules) (hL : Scheme.Modules.IsInvertible L) (L' : X'.Modules)
    (e : (Scheme.Modules.pullback c).obj L ≅ L')
    {M : ℕ} (𝔔 : Scheme.Modules.ProjPresentation L' f' M) :
    ∃ (N : ℕ) (𝔓 : Scheme.Modules.ProjPresentation L f N) (𝔓' : Scheme.Modules.ProjPresentation L'
      f' N),
      IsPullback c 𝔓'.toProj 𝔓.toProj (ProjSpace.map S S' N) ∧
      ∀ j : Fin (M + 1), ∃ a : Fin (N + 1) → S',
        𝔔.σ j = ∑ l, ((f'.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (CommRingCat.of S')).inv.hom (a
          l))) • 𝔓'.σ l := by
  let : Algebra S Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of S)).inv ≫ f.appTop).hom.toAlgebra
  let : Module S Γ(L, ⊤) := Module.compHom _ (algebraMap S Γ(X, ⊤))
  let : Algebra S' Γ(X', ⊤) := ((Scheme.ΓSpecIso (.of S')).inv ≫ f'.appTop).hom.toAlgebra
  let P := (Modules.pullback c).obj L
  let : Module S' Γ(P, ⊤) := Module.compHom _ (algebraMap S' Γ(X', ⊤))
  obtain ⟨b, unit⟩ :=
    IsInvertible.exists_tensorProduct_linearEquiv_sections_pullback_of_flat S' f f' c hc L hL
  let d := 𝔔.changeModule e.symm
  obtain ⟨N, s, expand⟩ := commonGenerators b d.σ
  let pulled (i : Fin (N + 1)) := b (1 ⊗ₜ[S] s i)
  let coeff := algebraMap S' Γ(X', ⊤)
  have : Surjective c := by
    apply MorphismProperty.of_isPullback (P := @Surjective) hc.flip
    refine ⟨?_⟩
    rw [Spec.map_base]
    exact PrimeSpectrum.comap_surjective_of_faithfullyFlat
  obtain ⟨U, cover, frames⟩ :=
    IsInvertible.exists_iSup_eq_top_bijective_smul_of_span_pullback_of_surjective
      c L hL s pulled (fun i => unit (s i)) d.σ d.chartOpen d.chartOpen_cover d.frame
      (fun i => by
        obtain ⟨a, ha⟩ := expand i
        exact ⟨coeff ∘ a, ha⟩)
  obtain ⟨q, hs, _⟩ := exists_projPresentation_of_iSup_eq_top f L N s U cover frames
  obtain ⟨r, hr, _, square⟩ := ProjPresentation.exists_baseChange_of_isPullback hc q
  have values (i : Fin (N + 1)) : pulled i = r.σ i := by
    rw [hr, hs]
    exact unit (s i)
  refine ⟨N, q, r.changeModule e, square, ?_⟩
  intro j
  obtain ⟨a, ha⟩ := expand j
  refine ⟨a, ?_⟩
  have eq : 𝔔.σ j = e.hom.app ⊤ (d.σ j) :=
    (congr($(e.inv_hom_id).app ⊤ (𝔔.σ j))).symm
  change d.σ j = ∑ i, coeff (a i) • pulled i at ha
  rw [eq, ha, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Hom.app_smul, values]
  have scalar : coeff (a i) =
      (f'.appLE ⊤ ⊤ le_top).hom ((Scheme.ΓSpecIso (.of S')).inv.hom (a i)) := by
    change f'.app ⊤ ((Scheme.ΓSpecIso (.of S')).inv (a i)) = _
    rw [Scheme.Hom.app_eq_appLE]
    rfl
  rw [scalar]
  rfl

end AlgebraicGeometry.Scheme.Modules
