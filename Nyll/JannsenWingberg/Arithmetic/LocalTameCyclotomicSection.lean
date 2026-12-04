/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.LocalTameSection
public import Nyll.JannsenWingberg.Arithmetic.LocalTameQuotient
public import Nyll.JannsenWingberg.Arithmetic.AbsoluteWildImageProP
public import Nyll.JannsenWingberg.Arithmetic.FiniteCyclotomicContinuity
public import Nyll.JannsenWingberg.Arithmetic.PrimePowerSquareCharacter
public import Nyll.JannsenWingberg.Arithmetic.PrimePowerSquareImage
public import Nyll.JannsenWingberg.Tame.PrescribedActionSection
public import Nyll.JannsenWingberg.Tame.TamePresentation
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.ProCGroup
public import Nyll.ProCGroups.Topologies.ContinuousMonoidHom
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.FieldTheory.KrullTopology

/-! # The same original tame section with its prescribed finite cyclotomic action -/

public section

namespace JannsenWingberg.LocalTame

open SchemeTheory CyclotomicMarking

universe u v w

variable (A : Type u) (K : Type v) (Ω : Type w)
  [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Field K] [Field Ω] [Algebra A K] [IsFractionRing A K]
  [Algebra K Ω] [Algebra A Ω] [IsScalarTower A K Ω] [IsGalois K Ω]
  [IsLocalRing (normalizationCommAlgCat A Ω).carrier]
  (Q : Ideal (normalizationCommAlgCat A Ω).carrier) [Q.IsMaximal]

local notation "G" => Gal(Ω/K)
local notation "T" => TameQuotient A K Ω Q

/-- A prescribed finite lift of the caller's same actual tame character is
realized by a section of the same marked projection. The full wild image of
the Q-squared character is computed from the supplied actual fixed-root depth. -/
theorem exists_section_with_cyclotomic_action
    (p q : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField A) p]
    [∀ i : ℕ, HasEnoughRootsOfUnity Ω (p ^ i)]
    (hp2 : 2 < p) (hpq : p ∣ q) (eT : TamePresentation.Carrier q ≃ₜ* T)
    (s : ℕ) (hs : 0 < s)
    (hFixed : ∀ η : Ω, IsPrimitiveRoot η (p ^ s) →
      ∀ g ∈ wildSubgroup A K Ω Q, g η = η)
    (hMoved : ∃ η : Ω, IsPrimitiveRoot η (p ^ (s + 1)) ∧
      ∃ g ∈ wildSubgroup A K Ω Q, g η ≠ η)
    {ζ η : Ω} (hζ : IsPrimitiveRoot ζ ((p ^ s) ^ 2))
    (hη : IsPrimitiveRoot η (p ^ s)) (χ : T →ₜ* (ZMod (p ^ s))ˣ)
    (hχ : ∀ g : G, χ (projection A K Ω Q g) = hη.autToPow K g)
    (ψ : TamePresentation.Carrier q →ₜ* (ZMod ((p ^ s) ^ 2))ˣ)
    (hψ : ∀ t, ZMod.unitsMap (dvd_pow_self (p ^ s) (by decide : (2 : ℕ) ≠ 0))
      (ψ t) = χ (eT t)) :
    let π := (ContinuousMonoidHom.toContinuousMonoidHom eT.symm).comp (projection A K Ω Q)
    ∃ sG : TamePresentation.Carrier q →ₜ* G,
      π.comp sG = ContinuousMonoidHom.id (TamePresentation.Carrier q) ∧
      (projection A K Ω Q).comp sG = ContinuousMonoidHom.toContinuousMonoidHom eT ∧
      (primePowerSquareRootCharacter K Ω p s hζ).comp sG = ψ := by
  intro π
  let c := primePowerSquareRootCharacter K Ω p s hζ
  let reduce := ZMod.unitsMap (dvd_pow_self (p ^ s) (by decide : (2 : ℕ) ≠ 0))
  have hπ : Function.Surjective π :=
    eT.symm.surjective.comp (projection_surjective A K Ω Q)
  have hker : π.toMonoidHom.ker = wildSubgroup A K Ω Q :=
    markedProjection_ker A K Ω Q q eT
  have hP : ProCGroups.ProC.HasPGroupOpenNormalBasis p π.toMonoidHom.ker := by
    rw [hker]
    exact normalizationWildImage_hasPGroupOpenNormalBasis A K Ω Q p
  have hImage : π.toMonoidHom.ker.map c.toMonoidHom = reduce.ker := by
    rw [hker]
    exact image_primePowerSquareRootCharacter_of_fixed_depth hp2
      (wildSubgroup A K Ω Q) s hs hFixed hMoved hζ
  have hReduction (g : G) : reduce (c g) = reduce (ψ (π g)) := by
    calc
      reduce (c g) = primePowerRootCharacter K Ω p s hη g :=
        primePowerSquareRootCharacter_reduce K Ω p s hζ hη g
      _ = χ (projection A K Ω Q g) := (hχ g).symm
      _ = χ (eT (π g)) := congrArg χ (eT.apply_symm_apply (projection A K Ω Q g)).symm
      _ = reduce (ψ (π g)) := (hψ (π g)).symm
  have : T2Space G := krullTopology_t2
  obtain ⟨sG, hsection, hAction⟩ :=
    TamePresentation.exists_section_with_prescribed_action p q hpq π hπ hP
      c reduce ψ hReduction hImage
  refine ⟨sG, hsection, ?_, hAction⟩
  apply ContinuousMonoidHom.ext
  intro t
  apply eT.symm.injective
  exact (DFunLike.congr_fun hsection t).trans (eT.symm_apply_apply t).symm

end JannsenWingberg.LocalTame
