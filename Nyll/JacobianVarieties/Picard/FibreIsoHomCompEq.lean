/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Nyll.SchemeTheory.CategoryTheory.SchemeHomOver
public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.AlgebraicCurves.Geometry.Picard.Theta.ThetaBundle
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf

import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd

/-!
The iterated base-change fibre is isomorphic to the original fibre, compatibly with both
projections.
-/

@[expose] public section

section ProofImplementation

namespace JacobianVarieties.Picard.Proofs.FibreProjectionComparison

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard
open NeronModelInfra

theorem _root_.AlgebraicGeometry.RelPicard.exists_fibreIso_hom_comp_eq
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of R))
    {k : Type u} [Field k] (s : Spec (CommRingCat.of k) ⟶ T)
    (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
    (hx : s ≫ t = x) :
    ∃ φ : pullback (pullback.snd c t) s ≅ pullback c x,
      φ.hom ≫ pullback.snd c x = fibreAt c t s ∧
      φ.hom ≫ pullback.fst c x = pullback.fst (pullback.snd c t) s ≫ pullback.fst c t ∧
      φ.hom ≫ baseChangeSnd c (⟨s, hx⟩ : SchemeHomOver x t) =
        pullback.fst (pullback.snd c t) s := by
  let ψ : SchemeHomOver x t := ⟨s, hx⟩
  have square := RelPicard.isPullback_baseChangeSnd c ψ
  refine ⟨square.isoPullback.symm, square.isoPullback_inv_snd, ?_, square.isoPullback_inv_fst⟩
  change square.isoPullback.inv ≫ pullback.fst c x = _
  rw [← RelPicard.BaseChange.baseChangeSnd_fst' (cc := c) (ψ := ψ), ← Category.assoc,
    square.isoPullback_inv_fst]
end JacobianVarieties.Picard.Proofs.FibreProjectionComparison
end ProofImplementation
