/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.LocalTameQuotient
public import Nyll.JannsenWingberg.Arithmetic.AbsoluteWildImageProP
public import Nyll.JannsenWingberg.Tame.GeneralTameSection
public import Nyll.JannsenWingberg.Tame.TamePresentation
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.ProCGroup
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-! # A section of the same marked original tame projection -/

public section

namespace JannsenWingberg.LocalTame

open SchemeTheory

universe u v w

variable (A : Type u) (K : Type v) (Ω : Type w)
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field Ω] [Algebra A K] [IsFractionRing A K]
  [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]
  [IsLocalRing (normalizationCommAlgCat A Ω).carrier]
  (Q : Ideal (normalizationCommAlgCat A Ω).carrier) [Q.IsMaximal]

local notation "G" => Gal(Ω/K)
local notation "T" => TameQuotient A K Ω Q

/-- Transporting the original projection through the same marked equivalence
keeps its kernel equal to the literal original wild image. -/
theorem markedProjection_ker (q : ℕ) (eT : TamePresentation.Carrier q ≃ₜ* T) :
    ((ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp
      (projection A K Ω Q)).toMonoidHom.ker = wildSubgroup A K Ω Q := by
  calc
    ((ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp
        (projection A K Ω Q)).toMonoidHom.ker =
        (projection A K Ω Q).toMonoidHom.ker :=
      MonoidHom.ker_comp_of_injective (projection A K Ω Q).toMonoidHom
        eT.symm.toMulEquiv.toMonoidHom eT.symm.injective
    _ = wildSubgroup A K Ω Q := QuotientGroup.ker_mk' (wildSubgroup A K Ω Q)

/-- The caller's same marked tame equivalence lifts to a section in the
original Galois group. Its kernel is proved to be the original wild image,
whose pro-p structure is supplied by the actual normalization. -/
theorem exists_section_of_markedTameEquiv
    (p q : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField A) p]
    (hpq : p ∣ q) (eT : TamePresentation.Carrier q ≃ₜ* T) :
    let π := (ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp (projection A K Ω Q)
    ∃ s : TamePresentation.Carrier q →ₜ* G,
      π.comp s = ContinuousMonoidHom.id (TamePresentation.Carrier q) ∧
      (projection A K Ω Q).comp s = ContinuousMonoidHom.toContinuousMonoidHom eT := by
  intro π
  have hπ : Function.Surjective π :=
    eT.symm.surjective.comp (projection_surjective A K Ω Q)
  have hker : π.toMonoidHom.ker = wildSubgroup A K Ω Q :=
    markedProjection_ker A K Ω Q q eT
  have hP : ProCGroups.ProC.HasPGroupOpenNormalBasis p π.toMonoidHom.ker := by
    rw [hker]
    exact normalizationWildImage_hasPGroupOpenNormalBasis A K Ω Q p
  have : T2Space G := krullTopology_t2
  obtain ⟨s, hs⟩ := TamePresentation.exists_section_of_proP_kernel_of_dvd p q hpq π hπ hP
  refine ⟨s, hs, ?_⟩
  apply ContinuousMonoidHom.ext
  intro t
  apply eT.symm.injective
  exact (DFunLike.congr_fun hs t).trans (eT.symm_apply_apply t).symm

end JannsenWingberg.LocalTame
