/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.RingTheory.Flat.FiniteSubalgebra
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Localization.LocalizationLocalization
import StacksFrontier.RingTheory.Flat.ClosedSubset.DirectedColimit
import StacksFrontier.RingTheory.Flat.ClosedSubset.FlatAlongZeroLocus
import StacksFrontier.RingTheory.Flat.OpenFlatLocus

/-!
# Finite subalgebras with flat localization

A flat basic-open neighbourhood of the prime descends by finite-presentation
approximation. Localizing further gives the flat local ring at the finite stage.
-/

@[expose] public section

open scoped TensorProduct

private theorem exists_fg_tensor_rep
    {R₀ R B₀ : Type*} [CommRing R₀] [CommRing R] [CommRing B₀] [Algebra R₀ R] [Algebra R₀ B₀]
    (g : R ⊗[R₀] B₀) :
    ∃ E : Subalgebra R₀ R, E.FG ∧
      ∃ z : E ⊗[R₀] B₀, Algebra.TensorProduct.map E.val (AlgHom.id R₀ B₀) z = g := by
  classical
  obtain ⟨terms, hterms⟩ := TensorProduct.exists_finset g
  let coefficients : Finset R := terms.image Prod.fst
  let E := Algebra.adjoin R₀ (coefficients : Set R)
  have hmem (p : terms) : p.val.fst ∈ E :=
    Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem _ p.property))
  refine ⟨E, Subalgebra.fg_adjoin_finset coefficients,
    ∑ p : terms, (⟨p.val.fst, hmem p⟩ : E) ⊗ₜ[R₀] p.val.snd, ?_⟩
  rw [map_sum]
  simp only [Algebra.TensorProduct.map_tmul, Subalgebra.val_apply, AlgHom.id_apply]
  exact (Finset.sum_coe_sort terms (fun p : R × B₀ => p.fst ⊗ₜ[R₀] p.snd)).trans hterms.symm

private noncomputable def awayTensorEquiv
    {R₀ A A' B₀ : Type*} [CommRing R₀] [CommRing A] [CommRing A'] [CommRing B₀]
    [Algebra R₀ A] [Algebra R₀ A'] [Algebra R₀ B₀] [Algebra A A'] [IsScalarTower R₀ A A']
    (z : A ⊗[R₀] B₀) :
    A' ⊗[A] Localization.Away z ≃ₐ[A']
      Localization.Away (Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ A A')
        (AlgHom.id R₀ B₀) z) := by
  let T := A ⊗[R₀] B₀
  let U := A' ⊗[R₀] B₀
  let σ : T →ₐ[R₀] U :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom R₀ A A') (AlgHom.id R₀ B₀)
  let : Algebra T U := σ.toRingHom.toAlgebra
  have : IsScalarTower A T U := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsPushout A A' T U := by
    refine Algebra.IsPushout.tensorProduct_tensorProduct R₀ B₀ A A' (RingHom.ext fun b ↦ ?_)
    change σ (1 ⊗ₜ b) = 1 ⊗ₜ b
    change (algebraMap A A' 1) ⊗ₜ[R₀] b = _
    rw [map_one]
  let τ := (IsScalarTower.toAlgHom A T U).localizationAwayMap z (σ z) rfl
  let : Algebra (Localization.Away z) (Localization.Away (σ z)) := τ.toRingHom.toAlgebra
  have : IsScalarTower A (Localization.Away z) (Localization.Away (σ z)) :=
    IsScalarTower.of_algHom τ
  have : Algebra.IsPushout A A' (Localization.Away z) (Localization.Away (σ z)) :=
    Algebra.IsPushout.localizationAway_of_algebraMap_eq z (σ z) rfl
  exact Algebra.IsPushout.equiv A A' (Localization.Away z) (Localization.Away (σ z))

private theorem flat_atPrime_of_flat_away
    {A S : Type*} [CommRing A] [CommRing S] [Algebra A S] {g : S} (P : Ideal S) [P.IsPrime]
    (hg : g ∉ P) [Module.Flat A (Localization.Away g)] : Module.Flat A
      (Localization.AtPrime P) := by
  let eAway := IsLocalizedModule.linearEquiv (Submonoid.powers g)
    (Algebra.linearMap S (Localization.Away g)) (LocalizedModule.mkLinearMap (Submonoid.powers g) S)
  have : Module.Flat A (LocalizedModule.Away g S) :=
    Module.Flat.of_linearEquiv (eAway.restrictScalars A)
  let ePrime := IsLocalizedModule.linearEquiv P.primeCompl
    (LocalizedModule.mkLinearMap P.primeCompl S) (Algebra.linearMap S (Localization.AtPrime P))
  have : Module.Flat A (LocalizedModule.AtPrime P S) :=
    Module.Flat.localizedModule_atPrime_of_away (M := S) P g hg
  exact Module.Flat.of_linearEquiv (ePrime.restrictScalars A)

private theorem away_flat_witness {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FinitePresentation R S] (P : Ideal S) [P.IsPrime]
    [Module.Flat R (Localization.AtPrime P)] :
    ∃ g : S, g ∉ P ∧ Module.Flat R (Localization.Away g) := by
  let e := IsLocalizedModule.linearEquiv P.primeCompl (Algebra.linearMap S (Localization.AtPrime P))
    (LocalizedModule.mkLinearMap P.primeCompl S)
  have hP : Module.Flat R (LocalizedModule.AtPrime P S) :=
    Module.Flat.of_linearEquiv (e.restrictScalars R)
  obtain ⟨g, hg, hflat⟩ := Module.exists_away_flat_of_flat_atPrime (R := R) ⟨P, inferInstance⟩ hP
  let eg := IsLocalizedModule.linearEquiv (Submonoid.powers g)
    (LocalizedModule.mkLinearMap (Submonoid.powers g) S)
    (Algebra.linearMap S (Localization.Away g))
  exact ⟨g, hg, Module.Flat.of_linearEquiv (eg.restrictScalars R)⟩

private theorem awayFlatIff
    {R₀ A A' B₀ : Type*} [CommRing R₀] [CommRing A] [CommRing A'] [CommRing B₀]
    [Algebra R₀ A] [Algebra R₀ A'] [Algebra R₀ B₀] [Algebra A A'] [IsScalarTower R₀ A A']
    (z : A ⊗[R₀] B₀) :
    Module.Flat A' (A' ⊗[A] Localization.Away z) ↔
    Module.Flat A' (Localization.Away (Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom R₀ A A') (AlgHom.id R₀ B₀) z)) :=
  Module.Flat.equiv_iff (awayTensorEquiv (A' := A') z).toLinearEquiv

private theorem descendAway
    {R₀ R B₀ : Type*} [CommRing R₀] [CommRing R] [CommRing B₀]
    [Algebra R₀ R] [Algebra R₀ B₀] [IsNoetherianRing R₀] [Algebra.FiniteType R₀ B₀]
    (E : Type*) [CommRing E] [Algebra R₀ E] [Algebra E R] [IsScalarTower R₀ E R]
    [IsNoetherianRing E] (z : E ⊗[R₀] B₀)
    (g : R ⊗[R₀] B₀) (hz : Algebra.TensorProduct.map
      (IsScalarTower.toAlgHom R₀ E R) (AlgHom.id R₀ B₀) z = g)
    [Module.Flat R (Localization.Away g)] :
    ∃ F : Subalgebra E R, F.FG ∧ Module.Flat F (F ⊗[E] Localization.Away z) := by
  have : Algebra.FinitePresentation E (E ⊗[R₀] B₀) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Module.Flat R (R ⊗[E] Localization.Away z) := by
    rw [awayFlatIff, hz]
    infer_instance
  obtain ⟨F, hF, _, hFlatF⟩ :=
    Module.Flat.exists_fg_subalgebra_flat_tensorProduct (R₀ := E) (B₀ := Localization.Away z)
      (∅ : Finset R)
  exact ⟨F, hF, hFlatF⟩

/-- Flatness at a prime descends to its contraction over a finitely generated subalgebra. -/
theorem Module.Flat.exists_fg_subalgebra_flat_localization_tensorProduct
    {R₀ R B₀ : Type*} [CommRing R₀] [CommRing R] [CommRing B₀]
    [Algebra R₀ R] [Algebra R₀ B₀] [IsNoetherianRing R₀] [Algebra.FiniteType R₀ B₀]
    (P : Ideal (R ⊗[R₀] B₀)) [P.IsPrime]
    [Module.Flat R (Localization.AtPrime P)] :
    ∃ R₁ : Subalgebra R₀ R, R₁.FG ∧
      Module.Flat R₁ (Localization.AtPrime
        (P.comap (Algebra.TensorProduct.map R₁.val (AlgHom.id R₀ B₀)).toRingHom)) := by
  have : Algebra.FinitePresentation R₀ B₀ :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨g, hg, hflat⟩ := away_flat_witness (R := R) P
  obtain ⟨E, hE, z, hz⟩ := exists_fg_tensor_rep g
  have : Algebra.FiniteType R₀ E := (Subalgebra.fg_iff_finiteType E).mp hE
  have : IsNoetherianRing E := Algebra.FiniteType.isNoetherianRing R₀ E
  obtain ⟨F, hF, hFlatF⟩ := descendAway (↥E) z g hz
  let G : Subalgebra R₀ R := F.restrictScalars R₀
  have fgt : Algebra.FiniteType R₀ (↥F) :=
    (Algebra.FiniteType.trans ((Subalgebra.fg_iff_finiteType E).mp hE)
      ((Subalgebra.fg_iff_finiteType F).mp hF))
  have hG : G.FG := (Subalgebra.fg_iff_finiteType G).mpr fgt
  let l := IsScalarTower.toAlgHom R₀ (↥E) (↥F)
  let i := AlgHom.id R₀ B₀
  let w : G ⊗[R₀] B₀ := Algebra.TensorProduct.map l i z
  have hcomp : G.val.comp l = E.val := AlgHom.ext fun _ ↦ rfl
  have hw : Algebra.TensorProduct.map G.val i w = g := by
    change ((Algebra.TensorProduct.map G.val i).comp (Algebra.TensorProduct.map l i)) z = g
    erw [← Algebra.TensorProduct.map_comp, hcomp]
    simp only [i, AlgHom.id_comp, hz]
  have hflatw := (awayFlatIff (A' := ↥F) z).mp hFlatF
  let Q := P.comap (Algebra.TensorProduct.map G.val i).toRingHom
  have off : w ∉ Q := by
    change Algebra.TensorProduct.map G.val i w ∉ P
    rw [hw]
    exact hg
  exact ⟨G, hG, @flat_atPrime_of_flat_away (↥G) _ _ _ _ w Q inferInstance off hflatw⟩
