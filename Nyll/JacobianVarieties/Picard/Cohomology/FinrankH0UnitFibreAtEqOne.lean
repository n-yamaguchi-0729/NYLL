/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Morphisms.AppLECongr

public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.AlgEquivZeroCut
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverLinearEquivSectionsOfH0

import Nyll.AlgebraicCurves.Geometry.Picard.BaseChange.IsPullbackBaseChangeSnd
import Nyll.AlgebraicCurves.Geometry.Schemes.Cohomology.TwoAffineCoverFinrankH0UnitFibreEqOne

/-!
# One-dimensional sections of the unit sheaf on a fibre

A bijective scalar map identifies the global sections of the fibre with its field.
The Cartesian fibre identification transports this result to any two-affine-open cover
of the fibre.
-/

@[expose] public section

section ProofImplementation

namespace JacobianVarieties.Picard.Proofs.FibreUnitSections

universe u


open _root_.CategoryTheory
open _root_.CategoryTheory.Limits
open _root_.CategoryTheory.MonoidalCategory
open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.RelPicard


open NeronModelInfra

theorem _root_.AlgebraicGeometry.RelPicard.finrank_H0_unit_fibreAt_eq_one_of_bijective_algebraMap
    {R : Type u} [CommRing R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    (k : Type u) [Field k] (x : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R)) :
    let _ : Algebra k Γ(pullback c x, ⊤) :=
      Scheme.TwoAffineOpenCover.algebraOfHom (pullback.snd c x) ⊤
    Function.Bijective (algebraMap k Γ(pullback c x, ⊤)) →
    ∀ (𝒲 : (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).TwoAffineOpenCover),
      Module.finrank k (𝒲.sectionsOf (fibreAt c (𝟙 _) x)
        (SheafOfModules.unit
          (pullback (pullback.snd c (𝟙 (Spec (CommRingCat.of R)))) x).ringCatSheaf)).H0 = 1 := by
  intro sourceAlgebra hH0 𝒲
  let ψ : SchemeHomOver x (𝟙 (Spec (CommRingCat.of R))) := ⟨x, Category.comp_id x⟩
  let h := isPullback_baseChangeSnd c ψ
  let e := h.isoPullback.symm
  have he : e.hom ≫ pullback.snd c x = fibreAt c (𝟙 _) x := h.isoPullback_inv_snd
  apply Scheme.TwoAffineOpenCover.finrank_unit_of_bijective
  rw [← he, Scheme.Hom.comp_appTop, ← Category.assoc]
  change Function.Bijective ((Scheme.ΓSpecIso (.of k)).inv ≫
    (pullback.snd c x).appLE ⊤ ⊤ le_top).hom at hH0
  rw [Scheme.Hom.appLE_top_eq_appTop] at hH0
  have : IsIso e.hom.appTop := (Scheme.Γ.mapIso e.op).isIso_hom
  exact (ConcreteCategory.bijective_of_isIso e.hom.appTop).comp hH0

end JacobianVarieties.Picard.Proofs.FibreUnitSections
end ProofImplementation
