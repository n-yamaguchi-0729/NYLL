/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

import Nyll.SchemeTheory.Affine.FiniteSchemeAlgebra

/-! # Bounding the number of points by the finite degree -/

@[expose] public section

open CategoryTheory SchemeTheory.Affine.FiniteScheme

namespace AlgebraicGeometry.Scheme.Hom

universe u

private theorem points_le_dimension (k A : Type u) [Field k] [CommRing A] [Algebra k A]
    [Module.Finite k A] : Nat.card (PrimeSpectrum A) ≤ Module.finrank k A := by
  classical
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  let : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  let Q (i : MaximalSpectrum A) := A ⧸ i.asIdeal
  let reduce : A →ₗ[k] ∀ i, Q i :=
    LinearMap.pi fun i => (Ideal.Quotient.mkₐ k i.asIdeal).toLinearMap
  have onto : Function.Surjective reduce := by
    intro y
    obtain ⟨v, hv⟩ := (Ideal.quotientInfRingEquivPiQuotient
      (fun i : MaximalSpectrum A => i.asIdeal) (fun i _ => i.isCoprime_of_ne)).surjective y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective v
    exact ⟨x, hv⟩
  have : Module.Finite k (∀ i, Q i) := Module.Finite.of_surjective reduce onto
  let scalars : (MaximalSpectrum A → k) →ₗ[k] ∀ i, Q i :=
    LinearMap.pi fun i => (Algebra.linearMap k (Q i)).comp (LinearMap.proj i)
  have inj : Function.Injective scalars := by
    intro x y h
    funext i
    have := i.isMaximal
    exact (algebraMap k (Q i)).injective (congrFun h i)
  rw [Nat.card_congr IsArtinianRing.primeSpectrumEquivMaximalSpectrum,
    Nat.card_eq_fintype_card, ← Module.finrank_pi k]
  exact (scalars.finrank_le_finrank_of_injective inj).trans
    (reduce.finrank_le_finrank_of_surjective onto)

theorem natCard_le_finrank_of_isFinite
    {k : Type u} [Field k] {Z : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of k)) [IsFinite z]
    (t : Spec (CommRingCat.of k)) : Nat.card Z ≤ z.finrank t := by
  have : Flat z := by
    have : Flat (Spec.map (CommRingCat.ofHom (algebraMap k (coordinateAlgebra z)))) :=
      Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    rw [← coordinateIso_toBase z]
    infer_instance
  rw [Subsingleton.elim t (IsLocalRing.closedPoint k), ← finrank_coordinateAlgebra,
    Nat.card_congr (Scheme.homeoOfIso (coordinateIso z)).toEquiv]
  exact points_le_dimension k (coordinateAlgebra z)

end AlgebraicGeometry.Scheme.Hom
