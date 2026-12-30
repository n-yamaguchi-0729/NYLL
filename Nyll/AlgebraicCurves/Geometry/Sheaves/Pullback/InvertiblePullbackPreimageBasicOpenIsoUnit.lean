/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.SchemeTheory.Cohomology.Sheaves.CoherentBaseChange
public import Nyll.SchemeTheory.Modules.Tensor.TensorSections
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.TwoTermComplexSectionsEquivBaseChange
public import Nyll.AlgebraicCurves.Cohomology.Cech.BaseChange.CoherentBaseChangeTwoTermComplexOneTmulNeZero
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Frames.BasicOpenFrameFramePullback
public import Nyll.SchemeTheory.Modules.Frames.FrameLocality
public import Nyll.SchemeTheory.Modules.Frames.IsFrameOnPullbackIsoUnit

import Nyll.SchemeTheory.Modules.Frames.FrameTransitions
import Nyll.SchemeTheory.Modules.Frames.FrameDescent
import Nyll.SchemeTheory.Modules.Frames.IsoAppEqIsFrameOn
import StacksFrontier.Topology.Sheaves.Functors.Pushforward.ProperPushforward

/-! # Spreading a generator of a free rank-one space of sections -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TensorProduct
open AlgebraicCurves.Geometry.Sheaves.Proofs.FrameIso.AlgebraicGeometry.FrameTorsorGlue
  (map_le_refl)
open AlgebraicCurves.Geometry.Sheaves.Proofs
open Scheme_Modules_IsFrameOn_exists_isUnit_map_eq_mul_of_iso_tensorUnit.TwoChartCocycle
  (isFrameOn_unit_smul)

namespace AlgebraicGeometry.Scheme.Modules.IsInvertible

open AlgebraicGeometry.Scheme.TwoAffineOpenCover

/-- The coefficient of a nonzero section in a global basis is a unit. -/
private theorem fibreBasis {X : Scheme.{u}} {M : X.Modules}
    (i : M ≅ SheafOfModules.unit X.ringCatSheaf)
    (units : ∀ a : Γ(X, ⊤), a ≠ 0 → IsUnit a) (s : Γ(M, ⊤)) (ne : s ≠ 0) :
    IsFrameOn s ⊤ := by
  have frame := (isFrameOn_unitSection (X := X) (U := ⊤) ⊤).map_iso i.symm
  obtain ⟨a, ha, _⟩ := frame.existsUnique le_rfl le_rfl s
  rw [map_le_refl] at ha
  have nz : a ≠ 0 := fun h => ne (ha.symm.trans (by rw [h, zero_smul]))
  rw [← ha]
  exact isFrameOn_unit_smul frame a (units a nz)

/-- A section that survives at a trivial fibre with scalar functions gives a frame
on the inverse image of a basic neighbourhood of that fibre. -/
theorem basicOpenFrameOfNonzero
    {R : Type u} [CommRing R] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of R)) [UniversallyClosed f]
    {P : Y.Modules} (hP : IsInvertible P) (𝔭 : PrimeSpectrum R) (σ : Γ(P, ⊤))
    (hO : ∀ t : Γ(Limits.pullback f (specMap R 𝔭.asIdeal.ResidueField), ⊤), t ≠ 0 → IsUnit t)
    (htriv : Nonempty ((Scheme.Modules.pullback
        (Limits.pullback.fst f (specMap R 𝔭.asIdeal.ResidueField))).obj P ≅
      SheafOfModules.unit (Limits.pullback f (specMap R 𝔭.asIdeal.ResidueField)).ringCatSheaf))
    (survives : (show Γ((Scheme.Modules.pullback
        (Limits.pullback.fst f (specMap R 𝔭.asIdeal.ResidueField))).obj P, ⊤) from
      ((pullbackPushforwardAdjunction (Limits.pullback.fst f
        (specMap R 𝔭.asIdeal.ResidueField))).unit.app P).app ⊤ σ) ≠ 0) :
    ∃ g : R, g ∉ 𝔭.asIdeal ∧ IsFrameOn σ (f ⁻¹ᵁ PrimeSpectrum.basicOpen g) := by
  let K := 𝔭.asIdeal.ResidueField
  let p := Limits.pullback.fst f (specMap R K)
  let s : Γ((Scheme.Modules.pullback p).obj P, ⊤) :=
    ((pullbackPushforwardAdjunction p).unit.app P).app ⊤ σ
  obtain ⟨U, frame, maximal⟩ := hP.exists_frame_open_pullback p σ
  have image : Set.range p.base ⊆ (U : Set Y) := by
    rintro _ ⟨z, rfl⟩
    exact maximal ⊤ (fibreBasis htriv.some hO s survives) (show z ∈ (⊤ : (Limits.pullback f
      (specMap R K)).Opens) from trivial)
  dsimp only [p] at image
  rw [Scheme.Pullback.range_fst] at image
  have atPrime : specMap R K (⊥ : PrimeSpectrum K) = 𝔭 := by
    apply PrimeSpectrum.ext
    change Ideal.comap (algebraMap R K) ⊥ = 𝔭.asIdeal
    rw [← RingHom.ker_eq_comap_bot, Ideal.ker_algebraMap_residueField]
  obtain ⟨B, hB, mem, sub⟩ := Stacks.Topology.exists_isOpen_preimage_subset_of_isClosedMap
    f.isClosedMap U.isOpen (fun x (hx : f x = 𝔭) => image ⟨_, atPrime.trans hx.symm⟩)
  obtain ⟨_, ⟨g, rfl⟩, hg, incl⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open mem hB
  exact ⟨g, hg, frame.mono (fun _ hx => sub (incl hx))⟩

theorem exists_nonempty_pullback_preimage_basicOpen_iso_unit_of_forall_sections_linearEquiv
    {R : Type u} [CommRing R] [IsNoetherianRing R] {Y : Scheme.{u}} (f : Y ⟶ Spec (.of R))
    [IsProper f] [Flat f] (P : Y.Modules) (hP : Scheme.Modules.IsInvertible P)
    (hsec0 : letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom f P ⊤
      Nonempty (Γ(P, ⊤) ≃ₗ[R] R))
    (hsec : ∀ (C : Type u) [CommRing C] [Algebra R C],
      letI := Scheme.TwoAffineOpenCover.moduleSectionsOfHom (Limits.pullback.snd f (specMap R C))
        ((Scheme.Modules.pullback (Limits.pullback.fst f (specMap R C))).obj P) ⊤
      Nonempty (Γ((Scheme.Modules.pullback (Limits.pullback.fst f (specMap R C))).obj P, ⊤) ≃ₗ[C]
        C))
    (𝔭 : PrimeSpectrum R)
    (hO : ∀ t : Γ(Limits.pullback f (specMap R 𝔭.asIdeal.ResidueField), ⊤), t ≠ 0 → IsUnit t)
    (htriv : Nonempty ((Scheme.Modules.pullback
        (Limits.pullback.fst f (specMap R 𝔭.asIdeal.ResidueField))).obj P ≅
      SheafOfModules.unit (Limits.pullback f (specMap R 𝔭.asIdeal.ResidueField)).ringCatSheaf)) :
    ∃ g : R, g ∉ 𝔭.asIdeal ∧
      Nonempty ((Scheme.Modules.pullback (f ⁻¹ᵁ (PrimeSpectrum.basicOpen g)).ι).obj P ≅
        SheafOfModules.unit (↑(f ⁻¹ᵁ (PrimeSpectrum.basicOpen g)) : Scheme.{u}).ringCatSheaf) := by
  let _ := moduleSectionsOfHom f P ⊤
  obtain ⟨G, source, target, commute⟩ :=
    exists_twoTermComplex_sectionsEquiv_forall_baseChange f P hP.exists_trivialization
  obtain ⟨coord⟩ := hsec0
  let basis := source.symm.trans coord
  let σ := coord.symm 1
  have generator (x : G.C0) (hx : G.d x = 0) :
      ∃ r : R, x = r • (source σ : G.C0) := by
    let v : LinearMap.ker G.d := ⟨x, hx⟩
    have normal : basis (source σ) = 1 :=
      (congrArg coord (source.symm_apply_apply σ)).trans (coord.apply_symm_apply 1)
    have eq : v = basis v • source σ := by
      apply basis.injective
      rw [basis.map_smul, normal, smul_eq_mul, mul_one]
    exact ⟨basis v, congrArg Subtype.val eq⟩
  let K := 𝔭.asIdeal.ResidueField
  let p := Limits.pullback.fst f (specMap R K)
  let s : Γ((Scheme.Modules.pullback p).obj P, ⊤) :=
    ((pullbackPushforwardAdjunction p).unit.app P).app ⊤ σ
  have survives : s ≠ 0 := by
    intro zero
    apply G.one_tmul_ne_zero_of_forall_nonempty_H0_linearEquiv (source σ) generator
      (fun C _ _ => (hsec C).map fun e => (target C).symm.trans e) K
    have eq := commute K σ
    change target K s = _ at eq
    rw [zero, map_zero] at eq
    simpa only [Submodule.coe_zero, CoherentBaseChange.TwoTermComplex.kerBaseChangeHom_apply_coe,
      LinearMap.baseChange_tmul, Submodule.subtype_apply] using
      congrArg (fun z : G.H0 K => (z : K ⊗[R] G.C0)) eq.symm
  obtain ⟨g, hg, frame⟩ := basicOpenFrameOfNonzero f hP 𝔭 σ hO htriv survives
  exact ⟨g, hg, frame.nonempty_pullback_iso_unit _ le_top le_rfl⟩

end AlgebraicGeometry.Scheme.Modules.IsInvertible
