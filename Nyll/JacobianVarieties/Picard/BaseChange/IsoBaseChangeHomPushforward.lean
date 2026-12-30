/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Coherent.IsIsoBaseChangeHomPushforward
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle

/-! Base change for direct images with vanishing first cohomology. -/

open Stacks.AlgebraicGeometry.AffinePushforward (baseChangeNatTrans)

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open NeronModelInfra AlgebraicGeometry AlgebraicGeometry.RelPicard

noncomputable section

namespace JacobianVarieties.Picard.Proofs.PushforwardBaseChange.PFBCSketch

export AlgebraicGeometry.RelPicard (isPullback_baseChangeSnd)
export JacobianVarieties.Picard.Proofs.IsIso_baseChangeHom_pushforward_of_forall_fibre.PFBCSketch
  (fromSpec_comp_eq_specMap)

end JacobianVarieties.Picard.Proofs.PushforwardBaseChange.PFBCSketch

namespace AlgebraicGeometry.RelPicard

theorem isIso_baseChangeHom_pushforward_of_forall_fibre_of_twoAffineOpenCover
    (R : Type u) [CommRing R] [IsNoetherianRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of
      R))
    [IsProper c] [Flat c] (𝒱 : C.TwoAffineOpenCover)
    {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)}
      [LocallyOfFiniteType t]
    (ψ : SchemeHomOver t' t) (F : (pullback c t).Modules) (hF : Scheme.Modules.IsInvertible F) (n :
      ℕ)
    (hfib : ∀ (k : Type u) [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
      (𝒲 : (pullback (pullback.snd c t) s).TwoAffineOpenCover),
      Subsingleton (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H1 ∧
        Module.finrank k (𝒲.sectionsOf (fibreAt c t s) (fibreModule c t s F)).H0 = n) :
    IsIso ((baseChangeNatTrans
      (RelPicard.BaseChange.baseChangeSnd_snd' (cc := c) (ψ := ψ))).app F) :=
  baseChangeIsoOfFibreH1 R c 𝒱 ψ F hF (fun k _ s V => (hfib k s V).1)

end AlgebraicGeometry.RelPicard
