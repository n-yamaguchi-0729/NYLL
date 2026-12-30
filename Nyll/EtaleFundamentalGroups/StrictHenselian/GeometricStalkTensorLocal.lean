/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkFlat
public import Nyll.EtaleFundamentalGroups.StrictHenselian.FiniteEtaleChosenLocalization
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.TensorProduct.Maps
import StacksFrontier.AlgebraicGeometry.Morphisms.WeaklyEtale.IndEtale
import StacksFrontier.RingTheory.Etale.IndEtaleUniverse

/-!
# Closed-point local rings of a base-changed geometric stalk

Let `H` be the actual geometric etale stalk of `R`, and let `T` be a
strictly Henselian local `R`-algebra. At any prime of `T ⊗[R] H` over the
closed point of `T`, the map from `T` to the local ring is an isomorphism.

Ind-étaleness persists under base change, composition and localization.
The Stacks theorem for local weakly étale maps out of strictly Henselian
rings applies both to the double and to the triple overlap.

This is the local algebra needed for the double and triple overlaps in
Stacks Project, Lemma 58.10.6 (https://stacks.math.columbia.edu/tag/0BSB).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace EtaleFundamentalGroups.StrictHenselian

universe u

/-- The actual base-changed geometric stalk has the strictly Henselian
base as local ring at every point above its closed point. -/
theorem geometricStalk_tensor_localizationAtPrime_bijective
    {R Ω T : Type u} [CommRing R] [Field Ω] [CommRing T] [Algebra R T]
    [HenselianLocalRing T] [IsSepClosed (IsLocalRing.ResidueField T)]
    (φ : R →+* Ω) :
    let H := geometricStalk (Spec.map (CommRingCat.ofHom φ))
    let : Algebra R H := (geometricStalkStructureMap φ).toAlgebra
    ∀ (q : Ideal (T ⊗[R] H)) [q.IsPrime]
      [q.LiesOver (IsLocalRing.maximalIdeal T)],
      Function.Bijective (algebraMap T (Localization.AtPrime q)) := by
  intro H hH q hq hqover
  exact strictHenselian_weaklyEtale_localization_bijective (R := T)
    (Algebra.weaklyEtale_of_ind_etale (StacksDraft.indEtale_tensorProduct T
      (StacksDraft.indEtale_iff.mpr (geometricStalk_ind_etale φ)))) q

/-- The closed-point local rings of the actual triple tensor overlap
are the original strictly Henselian local base. -/
theorem geometricStalk_tripleTensor_localizationAtPrime_bijective
    {R Ω T : Type u} [CommRing R] [Field Ω] [CommRing T] [Algebra R T]
    [HenselianLocalRing T] [IsSepClosed (IsLocalRing.ResidueField T)]
    (φ : R →+* Ω) :
    let H := geometricStalk (Spec.map (CommRingCat.ofHom φ))
    let : Algebra R H := (geometricStalkStructureMap φ).toAlgebra
    ∀ (q : Ideal ((T ⊗[R] H) ⊗[R] H)) [q.IsPrime]
      [q.LiesOver (IsLocalRing.maximalIdeal T)],
      Function.Bijective (algebraMap T (Localization.AtPrime q)) := by
  intro H hH q hq hqover
  let B := T ⊗[R] H
  have h : StacksDraft.IndEtale R H :=
    StacksDraft.indEtale_iff.mpr (geometricStalk_ind_etale φ)
  exact strictHenselian_weaklyEtale_localization_bijective (R := T)
    (Algebra.weaklyEtale_of_ind_etale
      (StacksDraft.indEtale_comp (StacksDraft.indEtale_tensorProduct T h)
        (StacksDraft.indEtale_tensorProduct B h))) q

/-- Any map from the actual geometric stalk into a local algebra of a
strictly Henselian ring takes every germ into the image of that ring.
The compatibility equation is the ordinary base-ring square of the map. -/
theorem geometricStalk_hom_exists_strictHenselian_preimage
    {R Ω T L : Type u} [CommRing R] [Field Ω] [CommRing T] [CommRing L]
    [Algebra R T] [Algebra R L] [Algebra T L] [IsScalarTower R T L]
    [HenselianLocalRing T] [IsLocalRing L]
    [IsSepClosed (IsLocalRing.ResidueField T)]
    [IsLocalHom (algebraMap T L)] (φ : R →+* Ω)
    (g : geometricStalk (Spec.map (CommRingCat.ofHom φ)) →+* L)
    (hg : g.comp (geometricStalkStructureMap φ) = algebraMap R L)
    (a : geometricStalk (Spec.map (CommRingCat.ofHom φ))) :
    ∃ t : T, algebraMap T L t = g a := by
  let H := geometricStalk (Spec.map (CommRingCat.ofHom φ))
  let : Algebra R H := (geometricStalkStructureMap φ).toAlgebra
  let B := T ⊗[R] H
  let f : H →ₐ[R] L := { __ := g, commutes' := RingHom.congr_fun hg }
  let δ : B →ₐ[T] L := AlgHom.liftEquiv R T H L f
  let P : Ideal B := (IsLocalRing.maximalIdeal L).comap δ.toRingHom
  have : P.IsPrime := Ideal.comap_isPrime (IsLocalRing.maximalIdeal L) δ.toRingHom
  have : P.LiesOver (IsLocalRing.maximalIdeal T) := by
    constructor
    change IsLocalRing.maximalIdeal T =
      ((IsLocalRing.maximalIdeal L).comap δ.toRingHom).comap (algebraMap T B)
    rw [Ideal.comap_comap, show δ.toRingHom.comp (algebraMap T B) = algebraMap T L from
      RingHom.ext δ.commutes, IsLocalRing.maximalIdeal_comap]
  have hunit (s : P.primeCompl) : IsUnit (δ s) := by
    have hs : δ s ∉ IsLocalRing.maximalIdeal L := s.property
    exact not_not.mp hs
  let l : Localization.AtPrime P →ₐ[T] L := IsLocalization.liftAlgHom hunit
  obtain ⟨t, ht⟩ := (geometricStalk_tensor_localizationAtPrime_bijective (T := T) φ P).surjective
    (algebraMap B (Localization.AtPrime P) (1 ⊗ₜ[R] a))
  refine ⟨t, ?_⟩
  calc
    algebraMap T L t = l (algebraMap T (Localization.AtPrime P) t) := (l.commutes t).symm
    _ = l (algebraMap B (Localization.AtPrime P) (1 ⊗ₜ[R] a)) := congrArg l ht
    _ = δ (1 ⊗ₜ[R] a) := IsLocalization.lift_eq hunit _
    _ = g a := by
      change δ (1 ⊗ₜ[R] a) = f a
      rw [AlgHom.liftEquiv_tmul, one_smul]

end EtaleFundamentalGroups.StrictHenselian
