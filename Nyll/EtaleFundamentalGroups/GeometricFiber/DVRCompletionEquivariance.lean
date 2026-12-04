/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.DVRCompletionComparison
public import Nyll.SchemeTheory.RingTheory.AdicCompletion.RingEquivalence

/-! # DVR completion and residue equivariance -/

@[expose] public section

noncomputable section

open IsLocalRing

namespace EtaleFundamentalGroups.StrictHenselian

universe u

variable {D E : Type u} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
  [CommRing E] [IsDomain E] [IsDiscreteValuationRing E]

/-- Transporting a strict local DVR to another induces the same map on the
old and completed residue fields under the canonical residue equivalence. -/
theorem exists_dvrCompletionEquiv_of_ringEquiv (e : D ≃+* E) :
    let _ : IsLocalHom e.toRingHom :=
      isLocalHom_of_leftInverse e.symm.toRingHom e.symm_apply_apply
    ∃ H : AdicCompletion (maximalIdeal D) D ≃+* AdicCompletion (maximalIdeal E) E,
      let _ : IsLocalHom H.toRingHom :=
        isLocalHom_of_leftInverse H.symm.toRingHom H.symm_apply_apply
      (∀ d : D, H (algebraMap D (AdicCompletion (maximalIdeal D) D) d) =
        algebraMap E (AdicCompletion (maximalIdeal E) E) (e d)) ∧
      ∀ z : ResidueField D, dvrCompletionResidueEquiv E (ResidueField.map e.toRingHom z) =
        ResidueField.map H.toRingHom (dvrCompletionResidueEquiv D z) := by
  intro hLocal
  obtain ⟨H, hH⟩ := AdicCompletion.exists_ringEquivOfIdealMap (maximalIdeal D) (maximalIdeal E)
    e (map_ringEquiv_maximalIdeal e)
  have h₂ : IsLocalHom H.toRingHom :=
    isLocalHom_of_leftInverse H.symm.toRingHom H.symm_apply_apply
  refine ⟨H, hH, ?_⟩
  intro z
  obtain ⟨d, rfl⟩ := residue_surjective (R := D) z
  let Dhat := AdicCompletion (maximalIdeal D) D
  let Ehat := AdicCompletion (maximalIdeal E) E
  let a := algebraMap D Dhat
  let b := algebraMap E Ehat
  calc
    _ = dvrCompletionResidueEquiv E (residue E (e d)) :=
      congrArg (dvrCompletionResidueEquiv E) (ResidueField.map_residue e.toRingHom d)
    _ = residue Ehat (b (e d)) := dvrCompletionResidueEquiv_residue E (e d)
    _ = residue Ehat (H (a d)) := congrArg (residue Ehat) (hH d).symm
    _ = ResidueField.map H.toRingHom (residue Dhat (a d)) :=
      (ResidueField.map_residue H.toRingHom (a d)).symm
    _ = _ := congrArg (ResidueField.map H.toRingHom)
      (dvrCompletionResidueEquiv_residue D d).symm

end EtaleFundamentalGroups.StrictHenselian
