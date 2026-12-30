/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/


module

public import Nyll.EtaleFundamentalGroups.FiniteEtale.ProperLocalH0BaseChange
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.SchemeTheory.Modules.Functoriality.PullbackLocalSection
import Nyll.AlgebraicCurves.Cohomology.Sheaves.BaseChange.SectionsBaseChangeEquiv
import Nyll.SchemeTheory.Cohomology.Cech.ModuleSheafH0

/-!
# Actual section base change for proper geometrically reduced local families

The closed-fibre theorem supplies finite projectivity and kernel base change.
The Čech augmentation transfers those conclusions to the actual sections.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace AlgebraicGeometry.Scheme.Modules

universe u

open Scheme.TwoAffineOpenCover
open OModulePresheaf
  (finite_projective_H0_and_bijective_baseChange_of_proper_flat_of_etale_closedFiber
    exists_sectionsBaseChangeEquiv_of_bijective_ker)

/-- Étaleness of closed-fibre sections gives finite projective global sections
and arbitrary base change, with the actual pullback-unit formula. -/
theorem finite_projective_sections_and_baseChange_of_proper_flat_of_etale_closedFiber
    {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
    [IsProper f] [Flat f]
    (hEtaleFiber : (pullback.snd f
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))).appTop.hom.Etale) :
    let M : X.Modules := SheafOfModules.unit X.ringCatSheaf
    let : Module R Γ(M, ⊤) := moduleSectionsOfHom f M ⊤
    (Module.Finite R Γ(M, ⊤) ∧ Module.Projective R Γ(M, ⊤)) ∧
      ∀ (A : Type u) [CommRing A] [Algebra R A],
        let : Module A Γ((Scheme.Modules.pullback
            (pullback.fst f (specMap R A))).obj M, ⊤) :=
          moduleSectionsOfHom (pullback.snd f (specMap R A))
            ((Scheme.Modules.pullback (pullback.fst f (specMap R A))).obj M) ⊤
        ∃ e : A ⊗[R] Γ(M, ⊤) ≃ₗ[A]
            Γ((Scheme.Modules.pullback (pullback.fst f (specMap R A))).obj M, ⊤),
          ∀ (a : A) (s : Γ(M, ⊤)), e (a ⊗ₜ[R] s) =
            a • (show Γ((Scheme.Modules.pullback
                (pullback.fst f (specMap R A))).obj M, ⊤) from
              pullbackLocalSection (pullback.fst f (specMap R A)) s) := by
  intro M hRΓ
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let 𝒰 := _root_.AlgebraicGeometry.Scheme.OrderedAffineCover.ofCompact X
  have htriv := (Scheme.Modules.IsInvertible.unit X).exists_trivialization
  obtain ⟨hfin, hproj, hbij⟩ :=
    finite_projective_H0_and_bijective_baseChange_of_proper_flat_of_etale_closedFiber
      f 𝒰 hEtaleFiber
  refine ⟨?_, ?_⟩
  · let recoverSections := (globalSectionsCechH0Equiv f M 𝒰).symm
    have : Module.Finite R ((Scheme.Modules.toOModulePresheaf f M).H0 𝒰) := hfin
    have : Module.Projective R ((Scheme.Modules.toOModulePresheaf f M).H0 𝒰) := hproj
    exact ⟨Module.Finite.of_surjective recoverSections.toLinearMap recoverSections.surjective,
      Module.Projective.of_equiv recoverSections⟩
  · intro A _ _ _
    exact exists_sectionsBaseChangeEquiv_of_bijective_ker f 𝒰 M htriv A (hbij A)

end AlgebraicGeometry.Scheme.Modules
