/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.RingTheory.LocalRing.Etale
public import Mathlib.RingTheory.IsAdjoinRoot
public import Mathlib.RingTheory.Smooth.Flat
public import Nyll.EtaleFundamentalGroups.FiniteEtale.HenselianAscent
public import StacksFrontier.RingTheory.Henselian.Criteria
public import StacksFrontier.RingTheory.Henselian.EtaleLifting.IndEtale

/-!
# Finite étale local algebras over a complete local ring

Over a complete local base, a finite étale local algebra is
complete, hence Henselian, for its own maximal ideal.  Two such algebras with
isomorphic residue extensions are isomorphic over the base.  This is the
finite-residue replacement for imposing a separably closed residue field in
the strict-Henselian splitting argument.
-/

@[expose] public section

noncomputable section

namespace EtaleFundamentalGroups

open IsLocalRing

universe u

/-- Finite étale local algebras over a complete local ring with
isomorphic residue-field extensions are isomorphic over the base. -/
theorem exists_finiteEtaleLocalAlgEquivOfResidueAlgEquiv
    {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T]
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing T]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Module.Finite R S] [FaithfulSMul R S] [Algebra.Etale R S]
    [Module.Finite R T] [FaithfulSMul R T] [Algebra.Etale R T]
    (e : IsLocalRing.ResidueField S ≃ₐ[IsLocalRing.ResidueField R]
      IsLocalRing.ResidueField T) :
    Nonempty (S ≃ₐ[R] T) := by
  let : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  let : Algebra.IsIntegral R T := Algebra.IsIntegral.of_finite R T
  let : IsLocalHom (algebraMap R S) := Algebra.IsIntegral.isLocalHom R S
  let : IsLocalHom (algebraMap R T) := Algebra.IsIntegral.isLocalHom R T
  have : HenselianLocalRing S :=
    henselianLocalRing_of_finiteEtale_local_of_isAdicComplete (R := R) (S := S)
  have : HenselianLocalRing T :=
    henselianLocalRing_of_finiteEtale_local_of_isAdicComplete (R := R) (S := T)
  let πS := IsScalarTower.toAlgHom R S (ResidueField S)
  let πT := IsScalarTower.toAlgHom R T (ResidueField T)
  obtain ⟨f, hf⟩ := (HenselianLocalRing.existsUnique_algHom_residue_of_etale
    (S := T) ((e.toAlgHom.restrictScalars R).comp πS)).exists
  obtain ⟨g, hg⟩ := (HenselianLocalRing.existsUnique_algHom_residue_of_etale
    (S := S) ((e.symm.toAlgHom.restrictScalars R).comp πT)).exists
  change ∀ x, residue T (f x) = e (residue S x) at hf
  change ∀ y, residue S (g y) = e.symm (residue T y) at hg
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_⟩
  · apply (HenselianLocalRing.existsUnique_algHom_residue_of_etale (S := T) πT).unique
    · intro y
      change residue T (f (g y)) = residue T y
      rw [hf, hg, e.apply_symm_apply]
    · exact fun _ => rfl
  · apply (HenselianLocalRing.existsUnique_algHom_residue_of_etale (S := S) πS).unique
    · intro x
      change residue S (g (f x)) = residue S x
      rw [hg, hf, e.symm_apply_apply]
    · exact fun _ => rfl

end EtaleFundamentalGroups

end
