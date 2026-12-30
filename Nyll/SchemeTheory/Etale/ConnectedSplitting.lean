/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FiniteLocallyConstant.SplitOver
import StacksFrontier.Topology.Connected.FiniteFibres
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# A connected finite étale splitting cover

Over a connected affine scheme a finite étale morphism has constant rank.
Use a finite étale splitting algebra, and take a connected component of
its spectrum. The component is open and closed and still covers the base.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

namespace Stacks.Etale

universe u

private lemma exists_finite_split_spec {R B : CommRingCat.{u}} (φ : R ⟶ B)
    [IsFinite (Spec.map φ)] [Etale (Spec.map φ)] (n : ℕ)
    (hn : ∀ x, (Spec.map φ).finrank x = n) :
    ∃ (T : CommRingCat.{u}) (ψ : R ⟶ T), IsFinite (Spec.map ψ) ∧ Etale (Spec.map ψ) ∧
      Surjective (Spec.map ψ) ∧ IsSplitCover (pullback.snd (Spec.map φ) (Spec.map ψ)) := by
  have hfin := (IsFinite.SpecMap_iff φ).mp inferInstance
  have het := (HasRingHomProperty.Spec_iff (P := @Etale) (φ := φ)).mp inferInstance
  algebraize [φ.hom]
  have hφ : CommRingCat.ofHom (algebraMap (R : Type u) (B : Type u)) = φ := by
    rw [RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  have h : Module.rankAtStalk (R := (R : Type u)) (B : Type u) = n := by
    funext x
    rw [← Scheme.Hom.finrank_SpecMap_algebraMap, hφ]
    exact hn x
  obtain ⟨T, _, _, hf, hT, he, hs⟩ := Algebra.IsFiniteSplit.exists_tensorProduct_of_etale h
  let ψ := CommRingCat.ofHom (algebraMap (R : Type u) T)
  refine ⟨.of T, ψ, (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hT),
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr he),
    ((flat_and_surjective_SpecMap_iff _).mpr (RingHom.faithfullyFlat_algebraMap_iff.mpr hf)).2,
    ?_⟩
  rw [← hφ]
  refine (isSplitCover_iff_of_iso
    (f' := Spec.map (CommRingCat.ofHom (algebraMap T (T ⊗[R] B))))
    (pullbackSymmetry _ _ ≪≫ pullbackSpecIso R T B) ?_).mpr
    (isSplitCover_specMap_algebraMap T _)
  rw [Iso.trans_hom, Category.assoc, pullbackSpecIso_hom_fst', pullbackSymmetry_hom_comp_fst]

private lemma exists_finite_split {P X : Scheme.{u}} [IsAffine X] [ConnectedSpace X]
    (f : P ⟶ X) [IsFinite f] [Etale f] :
    ∃ (Y : Scheme.{u}) (g : Y ⟶ X), IsFinite g ∧ Etale g ∧ Surjective g ∧
      IsSplitCover (pullback.snd f g) := by
  let x := Classical.arbitrary X
  let p := pullback.snd f X.isoSpec.inv
  have : IsAffine (pullback f X.isoSpec.inv) := isAffine_of_isAffineHom p
  let e := (pullback f X.isoSpec.inv).isoSpec
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (e.inv ≫ p)
  have : IsFinite (Spec.map φ) := by rw [hφ]; infer_instance
  have : Etale (Spec.map φ) := by rw [hφ]; infer_instance
  have hn : ∀ y, (Spec.map φ).finrank y = f.finrank x := fun y ↦ by
    rw [hφ, Scheme.Hom.finrank_comp_left_of_isIso, Scheme.Hom.finrank_pullback_snd]
    exact f.isLocallyConstant_finrank.apply_eq_of_preconnectedSpace _ _
  obtain ⟨T, ψ, hf, he, hs, hsplit⟩ := exists_finite_split_spec φ _ hn
  refine ⟨Spec T, Spec.map ψ ≫ X.isoSpec.inv, inferInstance, inferInstance, inferInstance, ?_⟩
  apply (isSplitCover_pullback_snd_comp f X.isoSpec.inv (Spec.map ψ)).mp
  have h' := (isSplitCover_pullback_snd_iso_comp e (Spec.map φ) (Spec.map ψ)).mpr hsplit
  rwa [hφ, e.hom_inv_id_assoc] at h'

/-- A connected finite étale surjection splitting the given finite étale morphism. -/
theorem exists_connected_finite_etale_splitting {P X : Scheme.{u}} [IsAffine X]
    [ConnectedSpace X] (f : P ⟶ X) [IsFinite f] [Etale f] :
    ∃ (U : Scheme.{u}) (a : U ⟶ X), ConnectedSpace U ∧ IsFinite a ∧ Etale a ∧
      Surjective a ∧ Nonempty (IsSplitOver f a) := by
  obtain ⟨Y, g, hf, he, hs, h⟩ := exists_finite_split f
  let x := Classical.arbitrary X
  obtain ⟨y, -⟩ := g.surjective x
  have : Finite (ConnectedComponents Y) :=
    g.isOpenMap.finite_connectedComponents_of_finite_preimage_singleton_of_connectedSpace
      g.isClosedMap (g.finite_preimage_singleton x)
  let U : Y.Opens := ⟨connectedComponent y, (isClopen_connectedComponent_of_finite y).isOpen⟩
  have : IsClosedImmersion U.ι := IsClosedImmersion.of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]
    exact (isClopen_connectedComponent_of_finite y).isClosed)
  have : ConnectedSpace U.toScheme :=
    isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := y))
  let a := U.ι ≫ g
  have ha : IsClopen (Set.range a) := ⟨a.isClosedMap.isClosed_range, a.isOpenMap.isOpen_range⟩
  exact ⟨U.toScheme, a, inferInstance, inferInstance, inferInstance,
    ⟨Set.range_eq_univ.mp (ha.eq_univ (Set.range_nonempty _))⟩,
    ⟨(isSplitOverOfIsSplitCover f g h).comp U.ι⟩⟩

end Stacks.Etale
