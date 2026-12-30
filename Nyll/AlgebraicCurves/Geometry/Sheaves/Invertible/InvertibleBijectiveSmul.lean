/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Geometry.Picard.Functor.Functor
public import Nyll.AlgebraicCurves.Cohomology.Cech.TwoChart.SectionsOf
public import Nyll.AlgebraicCurves.Geometry.Schemes.Covers.OrderedAffineCoverComap
public import Nyll.SchemeTheory.Cohomology.Sheaves.ModuleSheafPresheaf
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.IsClosedSetOfLeFinrankSectionsPullbackResidueField
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.EqSumSmulPullbackSectionReduced
public import Nyll.AlgebraicCurves.Geometry.Sheaves.Frames.BasicOpenFrameFramePullback
public import Nyll.SchemeTheory.Modules.Frames.FrameLocality
public import Nyll.SchemeTheory.Cohomology.Cech.TwoAffineOpenCover

import Nyll.AlgebraicCurves.Geometry.Sheaves.Pullback.InvertiblePullbackPreimageBasicOpenIsoUnit
import Mathlib.Topology.JacobsonSpace

/-! # A surviving summand supplies a frame near a closed fibre -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme.Modules.IsInvertible

open AlgebraicGeometry.Scheme.TwoAffineOpenCover

private theorem scalarRank {K : Type u} [Field K] {W : Scheme.{u}} (q : W ⟶ Spec (.of K))
    (h : letI := algebraOfHom q ⊤; Function.Bijective (algebraMap K Γ(W, ⊤)))
    {N : W.Modules} (e : N ≅ SheafOfModules.unit W.ringCatSheaf) :
    letI := moduleSectionsOfHom q N ⊤
    Module.finrank K Γ(N, ⊤) = 1 := by
  let _ := algebraOfHom q ⊤
  let _ := moduleSectionsOfHom q N ⊤
  let iso := LinearEquiv.ofBijective ((toOModulePresheafHom q e.hom).app ⊤)
    (ConcreteCategory.bijective_of_isIso
      (((Scheme.Modules.toPresheaf W).mapIso e).app (Opposite.op ⊤)).hom)
  let scalar := LinearEquiv.ofBijective (Algebra.linearMap K Γ(W, ⊤)) h
  exact iso.finrank_eq.trans (scalar.finrank_eq.symm.trans (Module.finrank_self K))

/-- Both exceptional rank loci are locally closed and can therefore be tested at closed points. -/
private theorem rankOne {R : Type u} [CommRing R] [IsJacobsonRing R]
    (d : PrimeSpectrum R → ℕ) (sc : ∀ n, IsClosed {x | n ≤ d x})
    (atMax : ∀ m : PrimeSpectrum R,
      m.asIdeal.IsMaximal → d m = 1) (x : PrimeSpectrum R) : d x = 1 := by
  have absent (Z : Set (PrimeSpectrum R)) (loc : IsLocallyClosed Z)
      (bad : ∀ y ∈ Z, d y ≠ 1) : x ∉ Z := by
    intro hx
    obtain ⟨m, hm, cl⟩ := nonempty_inter_closedPoints (show Z.Nonempty from ⟨x, hx⟩) loc
    exact bad m hm (atMax m ((PrimeSpectrum.isClosed_singleton_iff_isMaximal m).mp
      (mem_closedPoints_iff.mp cl)))
  have lo : 1 ≤ d x := by
    by_contra nope
    exact absent _ (sc 1).isOpen_compl.isLocallyClosed
      (fun y hy e => hy (show 1 ≤ d y from e.ge)) nope
  have hi : ¬ 2 ≤ d x :=
    absent _ (sc 2).isLocallyClosed (fun y (hy : 2 ≤ d y) e => by omega)
  omega

theorem exists_bijective_smul_of_le_preimage_basicOpen_of_forall_isMaximal
    {R : Type u} [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] [IsJacobsonRing R] {Y :
      Scheme.{u}}
    (f : Y ⟶ Spec (.of R)) [IsProper f] [Flat f]
    (hO : ∀ 𝔭 : PrimeSpectrum R,
      letI := Scheme.TwoAffineOpenCover.algebraOfHom
        (Limits.pullback.snd f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField)) ⊤
      Function.Bijective (algebraMap 𝔭.asIdeal.ResidueField
        Γ(Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R 𝔭.asIdeal.ResidueField), ⊤)))
    (L : Y.Modules) (hL : Scheme.Modules.IsInvertible L)
    (htriv : ∀ 𝔪 : PrimeSpectrum R, 𝔪.asIdeal.IsMaximal →
      Nonempty ((Scheme.Modules.pullback
        (Limits.pullback.fst f (Scheme.TwoAffineOpenCover.specMap R 𝔪.asIdeal.ResidueField))).obj L
          ≅
        SheafOfModules.unit
          (Limits.pullback f (Scheme.TwoAffineOpenCover.specMap R
            𝔪.asIdeal.ResidueField)).ringCatSheaf))
    (𝔭 : PrimeSpectrum R) :
    ∃ (g : R) (m : Γ(L, ⊤)), g ∉ 𝔭.asIdeal ∧ ∀ V : Y.Opens, V ≤ f ⁻¹ᵁ (PrimeSpectrum.basicOpen g) →
      Function.Bijective fun a : Γ(Y, V) =>
        a • (L.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op m : Γ(L, V)) := by
  let d (x : PrimeSpectrum R) :=
    let _ := moduleSectionsOfHom (Limits.pullback.snd f (specMap R x.asIdeal.ResidueField))
      ((Scheme.Modules.pullback (Limits.pullback.fst f (specMap R x.asIdeal.ResidueField))).obj L) ⊤
    Module.finrank x.asIdeal.ResidueField
      Γ((Scheme.Modules.pullback (Limits.pullback.fst f (specMap R x.asIdeal.ResidueField))).obj L,
        ⊤)
  have rank := rankOne d
    (isClosed_setOf_le_finrank_sections_pullback_residueField f L hL.exists_trivialization)
    (fun m hm => scalarRank (Limits.pullback.snd f (specMap R m.asIdeal.ResidueField)) (hO m)
      (htriv m hm).some)
  obtain ⟨J, maximal, contains⟩ := Ideal.exists_le_maximal 𝔭.asIdeal 𝔭.isPrime.ne_top
  let m : PrimeSpectrum R := ⟨J, maximal.isPrime⟩
  let K := m.asIdeal.ResidueField
  let p := Limits.pullback.fst f (specMap R K)
  let q := Limits.pullback.snd f (specMap R K)
  let M := (Scheme.Modules.pullback p).obj L
  let _ := algebraOfHom q ⊤
  have constants : Function.Bijective (algebraMap K Γ(Limits.pullback f (specMap R K), ⊤)) := hO m
  have units (t : Γ(Limits.pullback f (specMap R K), ⊤)) (ht : t ≠ 0) : IsUnit t := by
    obtain ⟨r, rfl⟩ := constants.2 t
    exact (isUnit_iff_ne_zero.mpr (show r ≠ 0 from fun h => ht (by rw [h, map_zero]))).map _
  let _ := moduleSectionsOfHom q M ⊤
  have dim : Module.finrank K Γ(M, ⊤) = 1 := rank m
  have : Nontrivial Γ(M, ⊤) :=
    Module.nontrivial_of_finrank_pos (R := K) (by rw [dim]; exact Nat.zero_lt_one)
  obtain ⟨s, hs⟩ := exists_ne (0 : Γ(M, ⊤))
  obtain ⟨N, sections, coeff, expansion⟩ :=
    exists_eq_sum_smul_pullbackSection_of_isReduced_of_finrank_eq f L hL.exists_trivialization 1
      rank K
      (k := 1) (fun _ => s)
  obtain ⟨i, _, nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((expansion 0).symm.trans_ne hs)
  obtain ⟨g, hg, frame⟩ := basicOpenFrameOfNonzero f hL m (sections i) units (htriv m maximal)
    (fun zero => nz (by rw [zero, smul_zero]))
  exact ⟨g, sections i, fun h => hg (contains h), fun _ sub => frame le_top sub⟩

end AlgebraicGeometry.Scheme.Modules.IsInvertible
