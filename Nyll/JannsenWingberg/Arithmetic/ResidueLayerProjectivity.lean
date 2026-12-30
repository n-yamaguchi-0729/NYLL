/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JannsenWingberg.Arithmetic.ResidueLayerRepresentation
public import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Sylow
import Nyll.JannsenWingberg.Arithmetic.FixedUniformizerExistence
import Nyll.JannsenWingberg.Arithmetic.ResidueNormalBasis
import Nyll.JannsenWingberg.FiniteAlgebra.ProjectivityTransport
import Nyll.JannsenWingberg.FiniteAlgebra.SubgroupProjectivity

/-! # Projectivity of the valuation layers in a tame local Galois extension -/

public section

namespace LocalFieldTheory

open Representation
open scoped MonoidAlgebra ValuativeRel

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
  [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
  [IsIntegralClosure 𝒪[L] 𝒪[K] L] (p : ℕ) [Fact p.Prime] [CharP 𝓀[L] p]

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [FiniteDimensional K L] [IsGalois K L] in
/-- Faithful residue action on the subgroup gives a projective residue representation by
the normal basis over the fixed residue field. -/
theorem residueZMod_projective_of_injective (H : Subgroup Gal(L/K))
    (hH : Function.Injective
      ((galoisGroupResidueAlgEquivHomOfIsIntegralClosure K L).comp H.subtype)) :
    letI := ZMod.algebra 𝓀[L] p
    Module.Projective (ZMod p)[H]
      (Representation.asModule ((residueZModRepresentation K L p).comp H.subtype)) := by
  let f := (galoisGroupResidueAlgEquivHomOfIsIntegralClosure K L).comp H.subtype
  let E := IntermediateField.fixedField f.range
  let eH : H ≃* f.range := MonoidHom.ofInjective hH
  let e : H ≃* Gal(𝓀[L]/E) := eH.trans (IntermediateField.subgroupEquivAlgEquiv f.range)
  let := ZMod.algebra 𝓀[L] p
  let := ZMod.algebraOfModule p E
  have : IsGalois E 𝓀[L] := IsGalois.of_fixed_field 𝓀[L] f.range
  have : SMulCommClass Gal(𝓀[L]/E) (ZMod p) 𝓀[L] :=
    ⟨fun σ a x => ZMod.map_smul σ a x⟩
  let ρ := ofDistribMulAction (ZMod p) Gal(𝓀[L]/E) 𝓀[L]
  have : Module.Free (ZMod p)[Gal(𝓀[L]/E)] ρ.asModule :=
    JannsenWingberg.Arithmetic.galoisNormalBasis_moduleFree_restrictScalars E 𝓀[L] (ZMod p)
  have hρ : ρ.comp e.toMonoidHom = (residueZModRepresentation K L p).comp H.subtype := by
    apply MonoidHom.ext
    intro σ
    apply LinearMap.ext
    intro x
    change (e σ) x = residueZModRepresentation K L p σ.val x
    rw [residueZModRepresentation_apply]
    exact congrFun (IntermediateField.coe_subgroupEquivAlgEquiv_apply f.range (eH σ)) x
  change Module.Projective (ZMod p)[H]
    (Representation.asModule ((residueZModRepresentation K L p).comp H.subtype))
  rw [← hρ]
  exact JannsenWingberg.projective_pullback_of_mulEquiv ρ e

/-- The actual maximal-ideal layer is projective when the residue action is faithful on a
subgroup whose index is invertible in the prime field. -/
theorem maximalIdealPowSuccQuot_projective_of_residue_injective (n : ℕ)
    (H : Subgroup Gal(L/K)) (hIndex : IsUnit (H.index : ZMod p))
    (hH : Function.Injective
      ((galoisGroupResidueAlgEquivHomOfIsIntegralClosure K L).comp H.subtype)) :
    letI := maximalIdealPowSuccQuotZModModule L p n
    Module.Projective (ZMod p)[Gal(L/K)]
      (maximalIdealPowSuccQuotZModRepresentation K L p n).asModule := by
  let := ZMod.algebra 𝓀[L] p
  let := maximalIdealPowSuccQuotZModModule L p n
  obtain ⟨ϖ, hϖ, hfix⟩ := exists_fixed_uniformizer_of_residue_injective K L H hH
  let ρ := maximalIdealPowSuccQuotZModRepresentation K L p n
  let σ := residueZModRepresentation K L p
  let e := maximalIdealPowSuccQuotResidueRepresentationEquiv K L p n H ϖ hϖ hfix
  have : Module.Projective (ZMod p)[H] (Representation.asModule (σ.comp H.subtype)) :=
    residueZMod_projective_of_injective K L p H hH
  have : Module.Projective (ZMod p)[H] (Representation.asModule (ρ.comp H.subtype)) :=
    JannsenWingberg.projective_of_intertwining_retract
      (U₁ := MaximalIdealPowSuccQuot L n) (U₂ := 𝓀[L])
      (ρ := ρ.comp H.subtype) (σ := σ.comp H.subtype)
      e.symm.toIntertwiningMap e.toIntertwiningMap e.apply_symm_apply
  exact JannsenWingberg.projective_of_isUnit_index H hIndex ρ

omit [CharP 𝓀[L] p] in
private theorem residue_injective_on_sylow (P : Sylow p Gal(L/K))
    (hTame : ¬ p ∣ (𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[K]) :
    Function.Injective ((galoisGroupResidueAlgEquivHomOfIsIntegralClosure K L).comp
      (P : Subgroup Gal(L/K)).subtype) := by
  let f := galoisGroupResidueAlgEquivHomOfIsIntegralClosure K L
  have hker : ¬ p ∣ Nat.card f.ker := by
    rw [galoisGroupResidueAlgEquivHomOfIsIntegralClosure_ker_card_eq_ramificationIdx K L]
    exact hTame
  have hcap : f.ker ⊓ (P : Subgroup Gal(L/K)) = ⊥ :=
    Subgroup.card_eq_one.mp <|
      (P.isPGroup.to_le inf_le_right).card_eq_or_dvd.resolve_right fun h =>
        hker (h.trans (Subgroup.card_dvd_of_le inf_le_left))
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro σ hσ
  have hm : σ.val ∈ f.ker ⊓ (P : Subgroup Gal(L/K)) := ⟨hσ, σ.property⟩
  exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp (hcap ▸ hm)))

/-- Every maximal-ideal layer of a finite tame local Galois extension is projective over the
group algebra of the residue prime field. -/
theorem maximalIdealPowSuccQuot_projective_of_prime_not_dvd_ramification (n : ℕ)
    (hTame : ¬ p ∣ (𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[K]) :
    letI := maximalIdealPowSuccQuotZModModule L p n
    Module.Projective (ZMod p)[Gal(L/K)]
      (maximalIdealPowSuccQuotZModRepresentation K L p n).asModule := by
  let P : Sylow p Gal(L/K) := Classical.choice inferInstance
  have hIndex : IsUnit ((P : Subgroup Gal(L/K)).index : ZMod p) :=
    (ZMod.isUnit_iff_coprime _ _).mpr
      (((Fact.out : p.Prime).coprime_iff_not_dvd).mpr P.not_dvd_index).symm
  exact maximalIdealPowSuccQuot_projective_of_residue_injective K L p n P hIndex
    (residue_injective_on_sylow K L p P hTame)

/-- The successive principal-unit layers are projective over the prime-field group algebra
in a finite tame local Galois extension. -/
theorem principalUnitsSuccQuot_projective_of_prime_not_dvd_ramification (n : ℕ) (hn : 1 ≤ n)
    (hTame : ¬ p ∣ (𝓂[L] : Ideal 𝒪[L]).ramificationIdx 𝒪[K]) :
    letI := principalUnitsSuccQuotZModModule L p n hn
    Module.Projective (ZMod p)[Gal(L/K)]
      (principalUnitsSuccQuotZModRepresentation K L p n hn).asModule := by
  let := maximalIdealPowSuccQuotZModModule L p n
  let := principalUnitsSuccQuotZModModule L p n hn
  have : Module.Projective (ZMod p)[Gal(L/K)]
      (maximalIdealPowSuccQuotZModRepresentation K L p n).asModule :=
    maximalIdealPowSuccQuot_projective_of_prime_not_dvd_ramification K L p n hTame
  let e := maximalIdealPowSuccQuotPrincipalUnitsRepresentationEquiv K L p n hn
  exact JannsenWingberg.projective_of_intertwining_retract
    (U₁ := Additive (PrincipalUnitsSuccQuot L n)) (U₂ := MaximalIdealPowSuccQuot L n)
    (ρ := principalUnitsSuccQuotZModRepresentation K L p n hn)
    (σ := maximalIdealPowSuccQuotZModRepresentation K L p n)
    e.symm.toIntertwiningMap e.toIntertwiningMap e.apply_symm_apply

end LocalFieldTheory
