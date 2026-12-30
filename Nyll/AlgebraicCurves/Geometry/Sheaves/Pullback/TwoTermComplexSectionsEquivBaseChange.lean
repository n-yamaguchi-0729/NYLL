/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.SchemeTheory.Cohomology.Cech.OrderedAffineCoverCech
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.SchemeTheory.Cohomology.Sheaves.CoherentBaseChange
public import Nyll.SchemeTheory.Cohomology.Cech.TwoChartCech
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.BaseChange.TwoTermComplexKerMapBaseChangeBijectiveModules
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.BaseChange.CochainBaseChangeEquiv
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Complexes.DZeroModulesEqZeroIffUnique
public import Nyll.AlgebraicCurves.Cohomology.Sheaves.Vanishing.SectionsTopEquivH0Modules

import Nyll.AlgebraicCurves.Cohomology.Sheaves.BaseChange.SectionsBaseChangeEquiv
import Nyll.SchemeTheory.Cohomology.Cech.ModuleSheafH0

/-! # A single finite model for global sections over every base algebra -/

@[expose] public section

open CategoryTheory Limits TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

open Scheme.TwoAffineOpenCover

theorem exists_twoTermComplex_sectionsEquiv_forall_baseChange
    {R : Type u} [CommRing R] [IsNoetherianRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R))
    [IsProper f] [Flat f] (M : X.Modules)
    (htriv : ∀ x : X, ∃ (U : X.Opens), x ∈ U ∧
      Nonempty ((Scheme.Modules.pullback U.ι).obj M ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))
        :
    ∃ (G : CoherentBaseChange.TwoTermComplex.{u, u} R)
      (ε₀ : let := Scheme.TwoAffineOpenCover.moduleSectionsOfHom f M ⊤
        Γ(M, ⊤) ≃ₗ[R] LinearMap.ker G.d)
      (ε : ∀ (A : Type u) [CommRing A] [Algebra R A],
        let := Scheme.TwoAffineOpenCover.moduleSectionsOfHom
          (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R A))
          ((Scheme.Modules.pullback
            (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).obj M) ⊤
        Γ((Scheme.Modules.pullback
            (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).obj M, ⊤) ≃ₗ[A] G.H0
              A),
      ∀ (A : Type u) [CommRing A] [Algebra R A] (m : Γ(M, ⊤)),
        ε A (show Γ((Scheme.Modules.pullback
                (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).obj M, ⊤) from
              (((Scheme.Modules.pullbackPushforwardAdjunction
                (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R A))).unit.app M).app ⊤)
                  m)
          = G.kerBaseChangeHom A (1 ⊗ₜ[R] ε₀ m) := by
  classical
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let U := Scheme.OrderedAffineCover.ofCompact X
  let d := (toOModulePresheaf f M).d U 0
  obtain ⟨G, i, j, sq, universal⟩ :=
    OModulePresheaf.exists_twoTermComplex_kerMapBaseChange_bijective_ofModules f M htriv U
  let compare := TwoChartCech.kerMap G.d d i j sq
  let e := LinearEquiv.ofBijective compare
    (TwoChartCech.kerMap_bijective_of_baseChange_self G.d d i j sq (universal R))
  let _ := moduleSectionsOfHom f M ⊤
  let aug : Γ(M, ⊤) ≃ₗ[R] LinearMap.ker d := globalSectionsCechH0Equiv f M U
  let source := aug.trans e.symm
  have triangle (m : Γ(M, ⊤)) : compare (source m) = aug m :=
    e.apply_symm_apply (aug m)
  choose target formula using
    (fun (A : Type u) [CommRing A] [Algebra R A] ↦
      OModulePresheaf.exists_extendedCyclesSectionsEquiv f U M htriv A)
  let model (A : Type u) [CommRing A] [Algebra R A] :=
    LinearEquiv.ofBijective (TwoChartCech.kerMapBaseChange G.d d i j sq A) (universal A)
  refine ⟨G, source, fun A _ _ ↦ ((model A).trans (target A)).symm, ?_⟩
  intro A _ _ m
  let g := Scheme.TwoAffineOpenCover.specMap R A
  let _ := moduleSectionsOfHom (Limits.pullback.snd f g)
    ((Scheme.Modules.pullback (Limits.pullback.fst f g)).obj M) ⊤
  rw [LinearEquiv.symm_apply_eq]
  symm
  change target A (TwoChartCech.kerMapBaseChange G.d d i j sq A
    (TwoChartCech.kerBaseChangeHom G.d A (1 ⊗ₜ[R] source m))) = _
  rw [TwoChartCech.kerMapBaseChange_kerBaseChangeHom, LinearMap.baseChange_tmul]
  change target A (TwoChartCech.kerBaseChangeHom d A (1 ⊗ₜ[R] compare (source m))) = _
  rw [triangle]
  exact (formula A 1 m).trans (one_smul A _)

end AlgebraicGeometry.Scheme.Modules
