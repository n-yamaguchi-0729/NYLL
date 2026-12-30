/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Nyll.EtaleFundamentalGroups.Completions.FiniteEtale.ResidueClassification
public import Mathlib.RingTheory.Etale.StandardEtale
public import StacksFrontier.RingTheory.Artinian.GaloisResidueLift
import StacksFrontier.RingTheory.Henselian.EtaleLifting.IndEtale
public import Nyll.EtaleFundamentalGroups.FiniteEtale.HenselianAscent
public import Nyll.EtaleFundamentalGroups.Kummer.RootCovers.Local.IteratedCompletion

/-!
# Trivializing a chosen finite étale local factor after a finite residue lift

Suppose `R → B` is a local map inducing an isomorphism on residue fields and
`D / B` is finite étale local.  Lift the actual finite separable residue field
`κ(D) / κ(R)` to the explicit finite étale local `R`-algebra constructed in
`Stacks.ArtinianGaloisLift.Lift`.  After base change to `B`, that lift is
isomorphic to `D`.

Étale lifting over the Henselian ring `D` realizes the residue isomorphism
by a map to `D`. Its image contains a lift of a residue generator, so the
induced map after base change is surjective. Equality of finite free ranks
then makes it an isomorphism.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

open Polynomial
open scoped TensorProduct

universe u v

/-- A finite integral algebra with a unique prime over the closed point of a
local base is local.  No separable-closedness hypothesis is involved. -/
theorem isLocalRing_of_unique_prime_over_maximal
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing R] [Module.Finite R S]
    (q : Ideal S) [q.IsPrime]
    [q.LiesOver (IsLocalRing.maximalIdeal R)]
    (hunique : ∀ Q : Ideal S, Q.IsPrime →
      Q.LiesOver (IsLocalRing.maximalIdeal R) → Q = q) :
    IsLocalRing S := by
  let : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  have hq_maximal : q.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := R) q <| by
      rw [← q.over_def (IsLocalRing.maximalIdeal R)]
      exact IsLocalRing.maximalIdeal.isMaximal R
  refine IsLocalRing.of_unique_max_ideal ⟨q, hq_maximal, ?_⟩
  intro Q hQ_maximal
  let : Q.IsPrime := hQ_maximal.isPrime
  exact hunique Q inferInstance
    ⟨(IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under R Q)).symm⟩

/-- The algebra map to the unique chosen factor is local. -/
theorem isLocalHom_of_unique_prime_over_maximal
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing R] [Module.Finite R S]
    (q : Ideal S) [q.IsPrime]
    [q.LiesOver (IsLocalRing.maximalIdeal R)]
    (hunique : ∀ Q : Ideal S, Q.IsPrime →
      Q.LiesOver (IsLocalRing.maximalIdeal R) → Q = q) :
    let : IsLocalRing S :=
      isLocalRing_of_unique_prime_over_maximal q hunique
    IsLocalHom (algebraMap R S) := by
  intro sharedOwner1
  let : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  apply (IsLocalRing.isLocalHom_iff_comap_closedPoint (algebraMap R S)).mpr
  apply PrimeSpectrum.ext
  exact IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under R (IsLocalRing.maximalIdeal S))

/-- A finite étale unique chosen factor is faithfully flat over the local
base. -/
theorem faithfullyFlat_of_unique_prime_over_maximal
    {R : Type u} {S : Type v} [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing R] [Module.Finite R S] [Algebra.Etale R S]
    (q : Ideal S) [q.IsPrime]
    [q.LiesOver (IsLocalRing.maximalIdeal R)]
    (hunique : ∀ Q : Ideal S, Q.IsPrime →
      Q.LiesOver (IsLocalRing.maximalIdeal R) → Q = q) :
    let : IsLocalRing S :=
      isLocalRing_of_unique_prime_over_maximal q hunique
    Module.FaithfullyFlat R S := by
  intro sharedOwner1
  let : IsLocalHom (algebraMap R S) :=
    isLocalHom_of_unique_prime_over_maximal q hunique
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

/-- A finite étale local factor over a complete local algebra with unchanged
residue field becomes the base change of the explicit finite residue lift.

The finite-dimensionality and separability hypotheses are facts about the
actual residue extension.  The iterated-root-cover comparison produces
them from finite étaleness and residue preservation. -/
theorem exists_baseChange_finiteEtaleResidueLift_algEquiv_of_residue_bijective
    {R B D : Type u} [CommRing R] [CommRing B] [CommRing D]
    [Algebra R B] [Algebra B D] [Algebra R D] [IsScalarTower R B D]
    [IsLocalRing R] [IsLocalRing B] [IsLocalRing D]
    [IsLocalHom (algebraMap R B)] [IsLocalHom (algebraMap B D)]
    [IsLocalHom (algebraMap R D)]
    [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
    [Module.Finite B D] [Algebra.Etale B D]
    [FiniteDimensional (IsLocalRing.ResidueField R)
      (IsLocalRing.ResidueField D)]
    [Algebra.IsSeparable (IsLocalRing.ResidueField R)
      (IsLocalRing.ResidueField D)]
    (hresidue : Function.Bijective
      (IsLocalRing.ResidueField.map (algebraMap R B))) :
    Nonempty ((B ⊗[R]
      Stacks.ArtinianGaloisLift.Lift R (IsLocalRing.ResidueField D)) ≃ₐ[B] D) := by
  let : Module.FaithfullyFlat B D :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  let k := IsLocalRing.ResidueField R
  let kB := IsLocalRing.ResidueField B
  let l := IsLocalRing.ResidueField D
  let : FiniteDimensional k l := inferInstanceAs <|
    FiniteDimensional (IsLocalRing.ResidueField R)
      (IsLocalRing.ResidueField D)
  let : Algebra.IsSeparable k l := inferInstanceAs <|
    Algebra.IsSeparable (IsLocalRing.ResidueField R)
      (IsLocalRing.ResidueField D)
  let pb : PowerBasis k l := Field.powerBasisOfFiniteOfSeparable k l
  let C := Stacks.ArtinianGaloisLift.Lift R l
  let X := B ⊗[R] C
  let : Module.Free B D := Module.free_of_flat_of_isLocalRing
  let : HenselianLocalRing D :=
    henselianLocalRing_of_finiteEtale_local_of_isAdicComplete
      (R := B) (S := D)
  let eResidue : k ≃ₐ[k] kB :=
    AlgEquiv.ofBijective (Algebra.ofId k kB) hresidue
  have hgen_kB : Algebra.adjoin kB {pb.gen} = ⊤ := by
    have hgen_k : Algebra.adjoin k {pb.gen} = ⊤ := pb.adjoin_gen_eq_top
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top]
    rw [Algebra.adjoin_singleton_eq_range_aeval, AlgHom.range_eq_top]
      at hgen_k
    intro y
    obtain ⟨p, hp⟩ := hgen_k y
    refine ⟨p.map (algebraMap k kB), ?_⟩
    rw [← hp, Polynomial.aeval_map_algebraMap]
  let e : IsLocalRing.ResidueField C ≃ₐ[k] l :=
    Stacks.ArtinianGaloisLift.residueFieldEquiv R l
  let ψ : C →ₐ[R] l := (e.toAlgHom.restrictScalars R).comp
    (IsScalarTower.toAlgHom R C (IsLocalRing.ResidueField C))
  obtain ⟨φC, hφC⟩ :=
    (HenselianLocalRing.existsUnique_algHom_residue_of_etale (S := D) ψ).exists
  obtain ⟨c, hc⟩ := IsLocalRing.residue_surjective (e.symm pb.gen)
  have hgen : Algebra.adjoin B {φC c} = ⊤ := by
    apply (IsLocalRing.adjoin_residue_eq_top_iff_adjoin_eq_top (φC c)).1
    rw [hφC]
    change Algebra.adjoin kB {e (IsLocalRing.residue C c)} = ⊤
    rw [hc, e.apply_symm_apply]
    exact hgen_kB
  let φ : X →ₐ[B] D := AlgHom.liftEquiv R B C D φC
  have hφ_surjective : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top]
    apply top_unique
    rw [← hgen]
    apply Algebra.adjoin_le
    rintro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst x
    refine ⟨1 ⊗ₜ[R] c, ?_⟩
    change (AlgHom.liftEquiv R B C D φC) (1 ⊗ₜ[R] c) = φC c
    rw [AlgHom.liftEquiv_tmul, one_smul]
  have hkB_finrank : Module.finrank k kB = 1 := by
    rw [← eResidue.toLinearEquiv.finrank_eq, Module.finrank_self]
  have hresidue_finrank : Module.finrank k l = Module.finrank kB l := by
    have h := Module.finrank_mul_finrank k kB l
    rw [hkB_finrank, one_mul] at h
    exact h.symm
  have hfinrank : Module.finrank B X = Module.finrank B D := by
    calc
      Module.finrank B X = Module.finrank R C :=
        Module.finrank_baseChange
      _ = Module.finrank k l := Stacks.ArtinianGaloisLift.finrank_lift R l
      _ = Module.finrank kB l := hresidue_finrank
      _ = Module.finrank B D :=
        (IsLocalRing.finrank_eq_finrank_residueField
          (R := B) (S := D)).symm
  exact ⟨AlgEquiv.ofBijective φ <|
    OrzechProperty.bijective_of_surjective_of_finrank_le
      φ.toLinearMap hφ_surjective hfinrank.le⟩

/-- A finite étale local algebra over a complete local algebra with unchanged
residue field is obtained by base change from a finite étale algebra over the
original local ring. -/
theorem exists_finiteEtaleResidueLift_of_residue_bijective
    {R B D : Type u} [CommRing R] [CommRing B] [CommRing D]
    [Algebra R B] [Algebra B D] [Algebra R D] [IsScalarTower R B D]
    [IsLocalRing R] [IsLocalRing B] [IsLocalRing D]
    [IsLocalHom (algebraMap R B)] [IsLocalHom (algebraMap B D)]
    [IsLocalHom (algebraMap R D)]
    [IsAdicComplete (IsLocalRing.maximalIdeal B) B]
    [Module.Finite B D] [Algebra.Etale B D]
    (hresidue : Function.Bijective
      (IsLocalRing.ResidueField.map (algebraMap R B))) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra R C)
      (_ : Module.Finite R C) (_ : Algebra.Etale R C),
      Nonempty ((B ⊗[R] C) ≃ₐ[B] D) := by
  let : Module.FaithfullyFlat B D :=
    Module.FaithfullyFlat.of_flat_of_isLocalHom
  let k := IsLocalRing.ResidueField R
  let kB := IsLocalRing.ResidueField B
  let l := IsLocalRing.ResidueField D
  let eResidue : k ≃ₐ[k] kB :=
    AlgEquiv.ofBijective (Algebra.ofId k kB) hresidue
  let : Module.Finite k kB :=
    Module.Finite.equiv eResidue.toLinearEquiv
  let : Module.Finite k l := Module.Finite.trans kB l
  let : Algebra.IsSeparable k kB :=
    AlgEquiv.Algebra.isSeparable eResidue
  let : Algebra.IsSeparable k l :=
    Algebra.IsSeparable.trans k kB l
  let C := Stacks.ArtinianGaloisLift.Lift R l
  refine ⟨C, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  exact exists_baseChange_finiteEtaleResidueLift_algEquiv_of_residue_bijective
    (R := R) (B := B) (D := D) hresidue

end EtaleFundamentalGroups

end
