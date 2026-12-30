/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Mathlib.Algebra.Algebra.Hom
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Opposites
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.RingTheory.Ideal.Prime
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Ring.Basic
public import StacksFrontier.Algebra.TrivSqZeroExtKernel
public import Nyll.SchemeTheory.Modules.Tensor.Monoidal
public import Nyll.JacobianVarieties.Picard.Deformation.PicDualNumberDeformationClassSpec
public import Nyll.JacobianVarieties.Picard.Deformation.UniqueEqAppLEAddEpsMulAppLE
public import Nyll.SchemeTheory.Modules.Frames.BasisMapEqIsAffineOpen
import Nyll.SchemeTheory.Modules.Frames.LocallyFreeBasis
import Nyll.SchemeTheory.Modules.Differentials.Frames
import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.IsoBaseChangeHomIsAffineHom

/-! # Transporting pushforward bases to a dual number thickening -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits NeronModelInfra
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.RelPicard

open MonoidalCategory Scheme.TwoAffineOpenCover

/-- Base changing a chart on an affine direct image gives a chart on the
whole inverse image, including non-affine opens of the new base. -/
private theorem directImageChart {X X' Y Y' : Scheme.{u}}
    {f : X ⟶ Y} [IsAffineHom f] {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {u : X' ⟶ X}
    (square : IsPullback u f' f g) {n : ℕ} {U : Y.Opens}
    (triv : Scheme.Modules.HasFreeModel n ((Scheme.Modules.pushforward f).obj (𝟙_ _)) U) :
    Scheme.Modules.HasFreeModel n ((Scheme.Modules.pushforward f').obj (𝟙_ _)) (g ⁻¹ᵁ U) := by
  have cmp := Scheme.Modules.isIso_baseChangeHom_of_isAffineHom square _
    (Scheme.Modules.IsInvertible.unit X).exists_trivialization
  let e := @asIso _ _ _ _ _ cmp ≪≫
    (Scheme.Modules.pushforward f').mapIso (Scheme.Modules.pullbackUnitIso u)
  exact (Scheme.Modules.HasFreeModel.pullback g triv).map fun i =>
    (Scheme.Modules.pullback (g ⁻¹ᵁ U).ι).mapIso e.symm ≪≫ i

theorem exists_forall_basis_pushforward_dualNumberThickening_of_forall_basis
    {R : Type u} [CommRing R] {C C' : Scheme.{u}} (c : C ⟶ Spec (.of R)) (c' : C' ⟶ Spec (.of R))
    (A : Type u) [CommRing A] [Algebra R A] (𝒱 : C.TwoAffineOpenCover) (𝒲 : C'.TwoAffineOpenCover)
    (f : HomOver (RingHom.id A) (𝒱.pullback c A) (pullback.snd c (specMap R A))
      (𝒲.pullback c' A) (pullback.snd c' (specMap R A)))
    (fε : HomOver (RingHom.id (DualNumber A))
      (𝒱.pullback c (DualNumber A)) (pullback.snd c (specMap R (DualNumber A)))
      (𝒲.pullback c' (DualNumber A)) (pullback.snd c' (specMap R (DualNumber A))))
    [IsAffineHom f.hom]
    (hsq : IsPullback fε.hom (dualNumberThickening A 𝒲 c').hom (dualNumberThickening A 𝒱 c).hom
      f.hom)
    (d : ℕ) (U : (Limits.pullback c (specMap R A)).Opens)
    (Uε : (Limits.pullback c (specMap R (DualNumber A))).Opens) (hUε : Uε = (dualNumberThickening A
      𝒱 c).hom ⁻¹ᵁ U)
    (e : Fin d → Γ((Scheme.Modules.pushforward f.hom).obj (𝟙_ _), U))
    (he : ∀ (W : (Limits.pullback c (specMap R A)).Opens) (hW : W ≤ U),
      ∃ b : Module.Basis (Fin d) Γ(Limits.pullback c (specMap R A), W)
          Γ((Scheme.Modules.pushforward f.hom).obj (𝟙_ _), W),
        ∀ i, b i = ((Scheme.Modules.pushforward f.hom).obj (𝟙_ _)).presheaf.map (homOfLE hW).op (e
          i)) :
    ∃ eε : Fin d → Γ((Scheme.Modules.pushforward fε.hom).obj (𝟙_ _), Uε),
      ∀ (W : (Limits.pullback c (specMap R (DualNumber A))).Opens) (hW : W ≤ Uε),
        ∃ b : Module.Basis (Fin d) Γ(Limits.pullback c (specMap R (DualNumber A)), W)
            Γ((Scheme.Modules.pushforward fε.hom).obj (𝟙_ _), W),
          ∀ i, b i = ((Scheme.Modules.pushforward fε.hom).obj (𝟙_ _)).presheaf.map (homOfLE hW).op
            (eε i) := by
  subst Uε
  apply Scheme.Modules.HasFreeModel.basisOnChart
  apply directImageChart hsq.flip
  exact Scheme.Modules.nonempty_pullback_iso_free_of_forall_exists_basis _ U e he

end AlgebraicGeometry.RelPicard
