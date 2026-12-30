/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.Pullback
public import Nyll.SchemeTheory.CategoryTheory.Pullback

public import Nyll.AlgebraicCurves.Geometry.Picard.Representability.RepresentsRelSubPicPullback

import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd

/-!
# The pullback square for a change of curve
-/

@[expose] public section

section ProofImplementation

namespace JacobianVarieties.Picard.Proofs.IsPullback_baseChangeSnd_curveChange

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
  GoodReductionJacobian AlgebraicGeometry.RelPicard

theorem _root_.AlgebraicGeometry.RelPicard.isPullback_baseChangeSnd_curveChange
    {R : Type u} [CommRing R] {C C' : Scheme.{u}}
    {c : C ⟶ Spec (CommRingCat.of R)} {c' : C' ⟶ Spec (CommRingCat.of R)}
    (f : C' ⟶ C) (hf : f ≫ c = c')
    {T T' : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of R)} {t' : T' ⟶ Spec (CommRingCat.of R)}
    (ψ : SchemeHomOver t' t) :
    IsPullback (baseChangeSnd c' ψ) (curveChange f hf t')
      (curveChange f hf t) (baseChangeSnd c ψ) := by
  refine IsPullback.of_bot ?_ (curveChange_baseChangeSnd f hf ψ).symm
    (RelPicard.isPullback_baseChangeSnd c ψ)
  simpa only [curveChange_snd] using RelPicard.isPullback_baseChangeSnd c' ψ
end JacobianVarieties.Picard.Proofs.IsPullback_baseChangeSnd_curveChange
end ProofImplementation
