/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Divisors.IntegerBoundaryComponents
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.Quotient
public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.PerfectKernel
public import Nyll.ProCGroups.Topologies.AdicRepresentations
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Boundary.ConnectedCoverCondition
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# Extension of an adic representation across an arithmetic boundary

A continuous representation over a complete Noetherian local ring with finite residue field
factors through the ambient fundamental group exactly when its residual representation does.
The extension is unique.
-/

@[expose] public section

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.FiniteEtale

open AlgebraicGeometry.CartierBoundary ProCGroups

namespace EtaleFundamentalGroups.CartierBoundary

/-- 完備 Noether 局所環に値を持つ連続表現が
`X` の基本群を経由することと、その剰余表現が連続的に経由することは同値であり、
元の表現の延長は存在すれば一意である。 -/
theorem representationExtension_iff_residue_and_unique
    {X : Scheme.{u}} [ConnectedSpace X] [IsLocallyNoetherian X]
    (D : X.EffectiveCartierDivisor) (hhor : IsHorizontal D)
    (hD : ConnectedCoverBoundaryCondition D)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (point : Spec (CommRingCat.of Ω) ⟶ D.val.supportComplement)
    (A : Type v) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
    [TopologicalSpace A] (hAdic : IsAdic (IsLocalRing.maximalIdeal A))
    [IsTopologicalRing A]
    [Finite (IsLocalRing.ResidueField A)]
    (p : ℕ) (_hp : p.Prime) [CharP (IsLocalRing.ResidueField A) p]
    (n : ℕ) (_hn : 1 ≤ n)
    (ρ : π₁ᵉᵗ(point) →ₜ* Matrix.GeneralLinearGroup (Fin n) A) :
    let : TopologicalSpace (IsLocalRing.ResidueField A) := ⊥
    let f := fundamentalGroupHom D.val.supportComplement.ι point
    let ρbar : π₁ᵉᵗ(point) →* Matrix.GeneralLinearGroup (Fin n)
        (IsLocalRing.ResidueField A) :=
      (Matrix.GeneralLinearGroup.map (IsLocalRing.residue A)).comp ρ.toMonoidHom
    ((∃ τ : π₁ᵉᵗ(point ≫ D.val.supportComplement.ι) →ₜ*
          Matrix.GeneralLinearGroup (Fin n) A,
        τ.comp f = ρ) ↔
      (∃ τbar : π₁ᵉᵗ(point ≫ D.val.supportComplement.ι) →ₜ*
          Matrix.GeneralLinearGroup (Fin n) (IsLocalRing.ResidueField A),
        τbar.toMonoidHom.comp f.toMonoidHom = ρbar)) ∧
      ((∃ τ : π₁ᵉᵗ(point ≫ D.val.supportComplement.ι) →ₜ*
          Matrix.GeneralLinearGroup (Fin n) A,
        τ.comp f = ρ) →
        ∃! τ : π₁ᵉᵗ(point ≫ D.val.supportComplement.ι) →ₜ*
          Matrix.GeneralLinearGroup (Fin n) A,
          τ.comp f = ρ) := by
  classical
  intro sharedOwner1 f ρbar
  have hsurj : Function.Surjective f := by
    rcases fundamentalGroupHom_surjective_ker_eq_strictInertiaClosure D hD.1 with ⟨hU, hf⟩
    let : ConnectedSpace D.val.supportComplement := hU
    exact (hf Ω point).1
  have hresidue : Continuous (IsLocalRing.residue A) := by
    have hm : IsOpen ((IsLocalRing.maximalIdeal A : Ideal A) : Set A) := by
      simpa only [pow_one] using (isAdic_iff.mp hAdic).1 1
    have : DiscreteTopology (IsLocalRing.ResidueField A) := discreteTopology_bot _
    rw [continuous_discrete_rng]
    intro y
    rcases IsLocalRing.residue_surjective (R := A) y with ⟨x, hx⟩
    have hpreimage : IsLocalRing.residue A ⁻¹' ({y} : Set (IsLocalRing.ResidueField A)) =
        (fun z : A => z - x) ⁻¹' (IsLocalRing.maximalIdeal A : Set A) := by
      ext z
      change IsLocalRing.residue A z = y ↔ z - x ∈ IsLocalRing.maximalIdeal A
      rw [← IsLocalRing.residue_eq_zero_iff, map_sub, hx, sub_eq_zero]
    rw [hpreimage]
    exact hm.preimage (continuous_id.sub continuous_const)
  let reduction : Matrix.GeneralLinearGroup (Fin n) A →ₜ*
      Matrix.GeneralLinearGroup (Fin n) (IsLocalRing.ResidueField A) :=
    { toMonoidHom := Matrix.GeneralLinearGroup.map (IsLocalRing.residue A)
      continuous_toFun := by
        apply Continuous.units_map
        exact continuous_id.matrix_map hresidue }
  constructor
  · constructor
    · rintro ⟨τ, hτ⟩
      refine ⟨reduction.comp τ, ?_⟩
      ext g : 1
      change reduction (τ (f g)) = reduction (ρ g)
      exact congrArg reduction (DFunLike.congr_fun hτ g)
    · rintro ⟨τbar, hτbar⟩
      have hboundary := boundaryKernel_topologicallyPerfect_and_prosolvableEquiv D hhor hD
      let : ConnectedSpace D.val.supportComplement := hboundary.1
      have hperfect : (commutator f.ker).topologicalClosure = ⊤ :=
        (hboundary.2 Ω point).1
      let ρK : f.ker →ₜ* Matrix.GeneralLinearGroup (Fin n) A :=
        { toMonoidHom := ρ.toMonoidHom.comp f.ker.subtype
          continuous_toFun := ρ.continuous_toFun.comp continuous_subtypeVal }
      have hmod : ∀ g : f.ker,
          Matrix.GeneralLinearGroup.map
            (Ideal.Quotient.mk (IsLocalRing.maximalIdeal A)) (ρK g) = 1 := by
        intro g
        change ρbar g.val = 1
        rw [← hτbar]
        change τbar (f g.val) = 1
        have hfg : f g.val = 1 := MonoidHom.mem_ker.mp g.property
        exact (congrArg τbar hfg).trans (map_one τbar)
      have htrivial : ∀ g : f.ker, ρK g = 1 :=
        adic_representation_eq_one_of_dense_commutator
          (IsLocalRing.maximalIdeal A) hAdic hperfect ρK hmod
      have hker : f.ker ≤ ρ.ker := by
        intro g hg
        exact MonoidHom.mem_ker.mpr (htrivial ⟨g, hg⟩)
      let τ₀ : π₁ᵉᵗ(point ≫ D.val.supportComplement.ι) →*
          Matrix.GeneralLinearGroup (Fin n) A :=
        f.toMonoidHom.liftOfSurjective hsurj ⟨ρ.toMonoidHom, hker⟩
      have hcomp : τ₀.comp f.toMonoidHom = ρ.toMonoidHom := by
        ext g : 1
        exact MonoidHom.liftOfRightInverse_comp_apply
          (f := f.toMonoidHom) (f_inv := Function.surjInv hsurj)
          (Function.rightInverse_surjInv hsurj) ⟨ρ.toMonoidHom, hker⟩ g
      have hcontinuous : Continuous τ₀ := by
        apply (Topology.IsQuotientMap.of_surjective_continuous
          hsurj f.continuous_toFun).continuous_iff.2
        change Continuous (τ₀.comp f.toMonoidHom)
        rw [hcomp]
        exact ρ.continuous_toFun
      refine ⟨⟨τ₀, hcontinuous⟩, ?_⟩
      apply ContinuousMonoidHom.toMonoidHom_injective
      exact hcomp
  · rintro ⟨τ, hτ⟩
    refine ⟨τ, hτ, ?_⟩
    intro τ' hτ'
    ext g : 1
    rcases hsurj g with ⟨u, rfl⟩
    exact (DFunLike.congr_fun hτ' u).trans (DFunLike.congr_fun hτ u).symm

end EtaleFundamentalGroups.CartierBoundary
