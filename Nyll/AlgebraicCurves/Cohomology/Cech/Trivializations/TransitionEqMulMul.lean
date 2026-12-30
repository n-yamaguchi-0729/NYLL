/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Tactic.Ring.RingNF
public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.Deformation.CechObstruction
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Sections.UnitAutSectionTransUnitAutSectionRefl
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.PullbackUnitIsoConjAppTopOneEqAppTop

public import Nyll.AlgebraicCurves.Cohomology.Cech.Trivializations.IsUnitTransitionTransitionFaceMulEq
public import Nyll.SchemeTheory.Modules.Invertible.UnitAutomorphisms

/-! # Change of frame by a unit

The global unit automorphism equivalence on an open subscheme identifies
its automorphisms with sections on the ambient open. Use both directions
of this correspondence to compare two systems of frames.
-/

public section

open CategoryTheory
universe u

namespace AlgebraicGeometry.Scheme.Modules
open TrivialisationTransport

variable {Y : Scheme.{u}}

theorem unitAutSection_injective (W : Y.Opens) : Function.Injective (unitAutSection W) := by
  intro e f h
  have eq : unitAutEquivUnits W.toScheme (Aut.of e) = unitAutEquivUnits W.toScheme (Aut.of f) := by
    apply Units.ext
    exact (ConcreteCategory.bijective_of_isIso W.topIso.hom).1 h
  exact congrArg Aut.asIso ((unitAutEquivUnits W.toScheme).injective eq)

theorem exists_unitAutSection (W : Y.Opens) {x : Γ(Y, W)} (hx : IsUnit x) :
    ∃ e : StructureAut W, unitAutSection W e = x := by
  let u := Units.map W.topIso.inv.hom.toMonoidHom hx.unit
  obtain ⟨e, he⟩ := (unitAutEquivUnits W.toScheme).surjective u
  refine ⟨e.asIso, ?_⟩
  change W.topIso.hom.hom (unitAutEquivUnits W.toScheme e).val = _
  rw [he]
  change W.topIso.hom.hom (W.topIso.inv.hom x) = _
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.inv_hom_id,
    CommRingCat.hom_id, RingHom.id_apply]

namespace CechTrivialisation

variable {𝒱 : Y.OrderedAffineCover} {𝓜 : Y.Modules}
    (τ σ : CechTrivialisation 𝒱 𝓜)

theorem restrict_normalized {a : 𝒱.ι} {W : Y.Opens} (h : W ≤ 𝒱.U a) :
    τ.restrict h = (restrictPullbackIsoOfLE 𝓜 h).symm ≪≫
      (pullback (Y.homOfLE h)).mapIso (τ a) ≪≫ pullbackUnitIso (Y.homOfLE h) := by
  apply Iso.ext
  simp only [restrict, restrictTrivialisation, restrictPullbackIsoOfLE, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_inv, Category.assoc]
  rfl

theorem ratio_restrict {a : 𝒱.ι} {W : Y.Opens} (h : W ≤ 𝒱.U a) :
    unitAutSection W ((τ.restrict h).symm ≪≫ σ.restrict h) =
      (Y.presheaf.map (homOfLE h).op).hom (unitAutSection (𝒱.U a) ((τ a).symm ≪≫ σ a)) := by
  rw [restrict_normalized τ h, restrict_normalized σ h]
  exact (congrArg (unitAutSection W) (ratio_map (pullback (Y.homOfLE h))
    (restrictPullbackIsoOfLE 𝓜 h).symm (pullbackUnitIso (Y.homOfLE h)) (τ a) (σ a))).trans
      (unitAutSection_conj h _)

theorem transition_change_frame (s : 𝒱.Idx 1) :
    σ.transition s = τ.transition s *
      (Y.presheaf.map (homOfLE (𝒱.inter_le s 0)).op).hom
        (unitAutSection _ ((σ (s.val 0)).symm ≪≫ τ (s.val 0))) *
      (Y.presheaf.map (homOfLE (𝒱.inter_le s 1)).op).hom
        (unitAutSection _ ((τ (s.val 1)).symm ≪≫ σ (s.val 1))) := by
  rw [← ratio_restrict σ τ (𝒱.inter_le s 0), ← ratio_restrict τ σ (𝒱.inter_le s 1),
    mul_comm (τ.transition s)]
  unfold transition transitionSection
  rw [← unitAutSection_trans, ← unitAutSection_trans]
  apply congrArg (unitAutSection _)
  exact ((congrArg (· ≪≫ ((τ.restrict (𝒱.inter_le s 1)).symm ≪≫
      σ.restrict (𝒱.inter_le s 1)))
    (symm_trans_trans_symm_trans (σ.restrict (𝒱.inter_le s 0))
      (τ.restrict (𝒱.inter_le s 0)) (τ.restrict (𝒱.inter_le s 1)))).trans
    (symm_trans_trans_symm_trans _ _ _)).symm

theorem exists_forall_transition_eq_mul_mul
    {Y : Scheme.{u}} {𝒱 : Y.OrderedAffineCover} {𝓜 : Y.Modules}
    (τ : Scheme.Modules.CechTrivialisation 𝒱 𝓜)
    (c c' : ∀ a : 𝒱.ι, Γ(Y, 𝒱.U a)) (hc : ∀ a : 𝒱.ι, c a * c' a = 1) :
    ∃ τ' : Scheme.Modules.CechTrivialisation 𝒱 𝓜,
      (∀ a : 𝒱.ι, Scheme.Modules.unitAutSection (𝒱.U a) ((τ a).symm ≪≫ τ' a) = c a) ∧
      ∀ s : 𝒱.Idx 1,
        τ'.transition s = τ.transition s *
          (Y.presheaf.map (homOfLE (𝒱.inter_le s 0)).op).hom (c' (s.val 0)) *
          (Y.presheaf.map (homOfLE (𝒱.inter_le s 1)).op).hom (c (s.val 1)) := by
  choose e val using fun a => exists_unitAutSection (𝒱.U a)
    (isUnit_iff_exists_inv.mpr ⟨c' a, hc a⟩)
  let σ : CechTrivialisation 𝒱 𝓜 := fun a => τ a ≪≫ e a
  have forward (a) : unitAutSection (𝒱.U a) ((τ a).symm ≪≫ σ a) = c a := by
    unfold σ
    erw [Iso.symm_self_id_assoc, val]
  have back (a) : unitAutSection (𝒱.U a) ((σ a).symm ≪≫ τ a) = c' a := by
    refine left_inv_eq_right_inv ?_ (hc a)
    erw [← forward a, ← unitAutSection_trans, symm_trans_trans_symm_trans, Iso.symm_self_id,
      unitAutSection_refl]
  refine ⟨σ, forward, fun s => ?_⟩
  rw [transition_change_frame τ σ s, forward, back]

end CechTrivialisation
end AlgebraicGeometry.Scheme.Modules
