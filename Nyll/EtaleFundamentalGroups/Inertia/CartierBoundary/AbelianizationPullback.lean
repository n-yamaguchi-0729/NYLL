/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase

public import Nyll.EtaleFundamentalGroups.Inertia.CartierBoundary.AbelianInvariance
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Boundary.ConnectedCoverStability
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenImmersionPullbackModel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FundamentalGroupComposition
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PullbackEquivalence
public import Nyll.ProCGroups.Abelian.TopologicalAbelianization
import Nyll.SchemeTheory.CategoryTheory.MorphismPropertyPullbackIso
import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedComposition
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenNormalExtendedQuotientKernel
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.ClosedCommutator
public import Nyll.ProCGroups.Topologies.QuotientMaps

/-!
# Abelianization after pulling an open normal cover across a boundary

The finite étale cover attached to an open normal subgroup pulls back to a connected
cover of the complement. On that cover, abelianization across the pulled-back boundary
shows that every continuous map to a finite discrete abelian group kills the local kernel.
-/

@[expose] public section

noncomputable section

attribute [local instance] AlgebraicGeometry.isEquivalence_finiteEtaleBaseChange_of_isIso

universe u

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory
open ProCGroups.FiniteStepSolvableQuotients

open AlgebraicGeometry.CartierBoundary

namespace EtaleFundamentalGroups.CartierBoundary

attribute [local instance] finiteEtaleOverCategory
  finiteEtaleHasPullbacksAlong finiteEtaleIsStableUnderBaseChangeAlong

/-- 条件 `(†)` の下で、開正規部分群の逆像から有限離散可換群への写像は境界核を消す。 -/
theorem boundary_openNormalFiniteDiscreteAbelianMapsKillKernel
    {X : Scheme.{u}} [ConnectedSpace X] [IsLocallyNoetherian X]
    (D : X.EffectiveCartierDivisor) (hhor : IsHorizontal D)
    (hD : ConnectedCoverBoundaryCondition D) [ConnectedSpace D.val.supportComplement]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (point : Spec (.of Ω) ⟶ D.val.supportComplement) :
    OpenNormalFiniteDiscreteAbelianMapsKillKernel
      (fundamentalGroupHom D.val.supportComplement.ι point) := by
  intro H
  let M := openNormalPullbackModel D.val.supportComplement.ι point H
  let D' : M.targetScheme.EffectiveCartierDivisor := D.comapFiniteEtale M.targetCover
  have hX : IsLocallyNoetherian
      ((Functor.fromPUnit X).obj M.targetCover.right) := by
    change IsLocallyNoetherian X
    infer_instance
  let : IsLocallyNoetherian M.targetScheme :=
    @LocallyOfFiniteType.isLocallyNoetherian _ _ M.targetCover.hom
      (inferInstance : LocallyOfFiniteType M.targetCover.hom) hX
  have hstability : IsHorizontal D' ∧ ConnectedCoverBoundaryCondition D' :=
    isHorizontal_and_boundaryCondition_comapFiniteEtale D hhor hD M.targetCover
      (inferInstance : ConnectedSpace M.targetScheme)
  have hgeneric : HasGeometricallyIntegralGenericComponents D'.val :=
    hD.2.2 M.targetCover (inferInstance : ConnectedSpace M.targetScheme)
  have hab := abelianizationEquiv_of_arithmeticBoundary D' hstability.1
    hstability.2.1 hstability.2.2.1 hgeneric
  let : ConnectedSpace D'.val.supportComplement := hab.1
  obtain ⟨e, he⟩ : ∃ e : M.sourceScheme ≅ D'.val.supportComplement,
      e.hom ≫ D'.val.supportComplement.ι = M.hom := by
    let ep : ((pullback D.val.supportComplement.ι).obj M.targetCover).left ≅
        D'.val.supportComplement := pullbackSupportComplementIso D.val M.targetCover
    let : ConnectedSpace ((pullback D.val.supportComplement.ι).obj M.targetCover).left :=
      ep.hom.homeomorph.connectedSpace_iff.mpr inferInstance
    let : IsConnected ((pullback D.val.supportComplement.ι).obj M.targetCover) :=
      isConnected_of_connectedSpace_left
        ((pullback D.val.supportComplement.ι).obj M.targetCover)
    let : IsGalois M.sourceCover := M.sourceIsGalois
    let : Mono M.inclusion := M.inclusionMono
    let : IsIso M.inclusion :=
      IsConnected.noTrivialComponent M.sourceCover M.inclusion
        (not_initial_of_inhabited (fiber point) M.sourcePoint)
    let : IsIso M.inclusion.hom :=
      (FiniteEtale.forget D.val.supportComplement).map_isIso M.inclusion
    let : IsIso M.inclusion.left :=
      (CategoryTheory.Over.forget (D.val.supportComplement : Scheme)).map_isIso
        M.inclusion.hom
    refine ⟨asIso M.inclusion.left ≪≫ ep, ?_⟩
    have hopen : ep.hom ≫ D'.val.supportComplement.ι =
        Limits.pullback.fst M.targetCover.hom D.val.supportComplement.ι := by
      change
        (pullbackRestrictIsoRestrict M.targetCover.hom D.val.supportComplement).hom ≫
          (M.targetCover.left.isoOfEq
            (D.val.supportComplement_comap M.targetCover.hom).symm).hom ≫
          D'.val.supportComplement.ι =
        Limits.pullback.fst M.targetCover.hom D.val.supportComplement.ι
      have hlast := Scheme.isoOfEq_hom_ι M.targetCover.left
        (D.val.supportComplement_comap M.targetCover.hom).symm
      exact
        (congrArg
          (fun k =>
            (pullbackRestrictIsoRestrict
              M.targetCover.hom D.val.supportComplement).hom ≫ k)
          hlast).trans
            (pullbackRestrictIsoRestrict_hom_ι _ _)
    simp only [Iso.trans_hom, asIso_hom, OpenNormalPullbackModel.hom,
      Category.assoc]
    rw [hopen]
  have hkill : ProCGroups.ProC.FiniteDiscreteAbelianMapsKillKernel
      (fundamentalGroupHom M.hom M.geometricPoint) := by
    let : (pullback e.hom).IsEquivalence := by
      unfold AlgebraicGeometry.FiniteEtale.pullback
      infer_instance
    let eg : π₁ᵉᵗ(M.geometricPoint) ≃ₜ* π₁ᵉᵗ(M.geometricPoint ≫ e.hom) :=
      fundamentalGroupEquivOfPullbackEquivalence e.hom M.geometricPoint
    obtain ⟨eab, heab⟩ := hab.2 Ω (M.geometricPoint ≫ e.hom)
    intro A _ _ _ _ φ a ha
    let φ' : π₁ᵉᵗ(M.geometricPoint ≫ e.hom) →ₜ* A :=
      φ.comp (ContinuousMonoidHom.ofClass eg.symm)
    have haComposite :
        fundamentalGroupHom (e.hom ≫ D'.val.supportComplement.ι) M.geometricPoint a = 1 := by
      rw [he]
      exact MonoidHom.mem_ker.mp ha
    have haComplement :
        fundamentalGroupHom D'.val.supportComplement.ι (M.geometricPoint ≫ e.hom)
          (eg a) = 1 := by
      have transport_eq_one {η η' : Spec (.of Ω) ⟶ M.targetScheme}
          (h : η = η') (b : π₁ᵉᵗ(η)) (hb : (h ▸ b) = 1) : b = 1 := by
        subst η'
        exact hb
      exact transport_eq_one (Category.assoc M.geometricPoint e.hom D'.val.supportComplement.ι) _
        ((fundamentalGroupHom_comp_of_eq e.hom D'.val.supportComplement.ι
          (e.hom ≫ D'.val.supportComplement.ι) rfl M.geometricPoint
          (Category.assoc M.geometricPoint e.hom D'.val.supportComplement.ι) a).trans haComposite)
    have haAb : (QuotientGroup.mk (eg a) :
        TopologicalAbelianization π₁ᵉᵗ(M.geometricPoint ≫ e.hom)) = 1 := by
      apply eab.injective
      rw [heab, haComplement, QuotientGroup.mk_one, map_one]
    apply MonoidHom.mem_ker.mpr
    calc
      φ a = φ' (eg a) := by
        change φ a = φ (eg.symm (eg a))
        rw [eg.symm_apply_apply]
      _ = ProCGroups.Abelian.TopologicalAbelianization.lift φ'
          (QuotientGroup.mk (eg a)) := rfl
      _ = 1 := by
        rw [haAb]
        exact map_one _
  exact ProCGroups.ProC.finiteDiscreteAbelianMapsKillKernel_of_continuousMulEquiv
    (ProCGroups.ContinuousMonoidHom.restrictPreimage
      (fundamentalGroupHom D.val.supportComplement.ι point) (H : Subgroup π₁ᵉᵗ(point ≫
          D.val.supportComplement.ι)))
    (fundamentalGroupHom M.hom M.geometricPoint)
    M.sourceEquiv M.targetEquiv M.commutes hkill

end EtaleFundamentalGroups.CartierBoundary
