/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Divisors.ClassGroup.ClassGroup
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Repartitions
public import Nyll.AlgebraicCurves.Cohomology.Adelic.Index
public import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver
public import Nyll.AlgebraicCurves.Differentials.Local.Order
public import Nyll.AlgebraicCurves.Divisors.Principal.Canonical
public import Nyll.AlgebraicCurves.Differentials.Residues.Basic
public import Nyll.AlgebraicCurves.Differentials.Kaehler.Weil
public import Nyll.AlgebraicCurves.Differentials.Regular.Regular
public import Nyll.AlgebraicCurves.Cohomology.Cech.DivisorSections
public import Nyll.AlgebraicCurves.Cohomology.SerrePairing
public import Nyll.AlgebraicCurves.Divisors.Correspondences.Correspondences
public import Nyll.AlgebraicCurves.Differentials.Maps.Maps
public import Nyll.AlgebraicCurves.Cohomology.Cech.Maps
public import Nyll.AlgebraicCurves.Differentials.Residues.FibreIdentity

/-! # Residue transfer off an arbitrary chart -/

public section

namespace AlgebraicCurve

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

private theorem sum_off_chart [HasCanonicalLocalResidueKStar K F]
    (ω : Ω[F⁄K]) (x : F) (S : Set (Place K F)) (T : Finset (Place K F))
    (away : ∀ v ∈ T, v ∉ S)
    (full : ∀ v, v ∉ S → kaehlerResidueTerm ω (diagonalHom K F x) v ≠ 0 → v ∈ T) :
    residueSumOffChart S ω x = ∑ v ∈ T, kaehlerResidueTerm ω (diagonalHom K F x) v := by
  classical
  rw [residueSumOffChart_def, finsum_eq_finsetSum_of_support_subset _ (s := T) ?_]
  · refine Finset.sum_congr rfl fun v hv => ?_
    rw [kaehlerResidueTerm_extendOffChart, ite_eq_right (away v hv)]
  intro v hv
  rw [Function.mem_support, kaehlerResidueTerm_extendOffChart] at hv
  split at hv
  · contradiction
  · exact full v ‹_› hv

theorem FibreResidueIdentityAlong.offChart
    [HasCanonicalLocalResidueKStar K F] [HasCanonicalLocalResidueKStar K F']
    [∀ v : Place K F, v.DCoordGenerates] [∀ w : Place K F', w.DCoordGenerates]
    [Nontrivial Ω[F⁄K]] [Nontrivial Ω[F'⁄K]]
    [HasCanonicalDivisor (K := K) (F := F)] [HasCanonicalDivisor (K := K) (F := F')]
    [HasPrincipalDivisors K F] [HasPrincipalDivisors K F']
    {φ : F →ₐ[K] F'} {hφ : φ.toRingHom.IsIntegral} (h : FibreResidueIdentityAlong φ hφ)
    (S : Set (Place K F)) (ω : Ω[F⁄K]) (x : F') :
    residueSumOffChart ((Place.restrictAlong φ hφ) ⁻¹' S) (Differential.pullbackAlong φ ω) x =
      residueSumOffChart S ω (traceFunAlong φ x) := by
  classical
  let r := Place.restrictAlong φ hφ
  let above := residueSupport_finite ⟨diagonalHom K F' x, diagonal_mem_adeleSpace x⟩
    (Differential.pullbackAlong φ ω)
  let below := residueSupport_finite ⟨diagonalHom K F (traceFunAlong φ x),
    diagonal_mem_adeleSpace _⟩ ω
  let T := (below.toFinset ∪ above.toFinset.image r).filter (· ∉ S)
  let U := T.biUnion (Place.fiberAlong φ hφ)
  have full (w : Place K F') : w ∈ U ↔ r w ∈ T := by
    simp only [U, Finset.mem_biUnion, Place.mem_fiberAlong]
    exact ⟨fun ⟨_, i, e⟩ => by subst_vars; exact i, fun i => ⟨_, i, rfl⟩⟩
  rw [sum_off_chart (Differential.pullbackAlong φ ω) x (r ⁻¹' S) U (fun w i => (Finset.mem_filter.mp
    ((full w).mp i)).2)
    (fun w i nz => (full w).mpr (Finset.mem_filter.mpr ⟨Finset.mem_union_right _
      (Finset.mem_image_of_mem r (above.mem_toFinset.mpr nz)), i⟩)),
    sum_off_chart ω (traceFunAlong φ x) S T (fun _ i => (Finset.mem_filter.mp i).2)
      (fun v i nz => Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (below.mem_toFinset.mpr nz),
        i⟩)]
  exact h.sum_over T U full ω x

theorem serrePairing_pullbackAlong_eq_serrePairing_traceAlong
    {K : Type*} {F : Type*} {F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
    [HasCanonicalLocalResidueKStar K F] [HasCanonicalLocalResidueKStar K F']
    [∀ v : Place K F, v.DCoordGenerates] [∀ w : Place K F', w.DCoordGenerates]
    [Nontrivial Ω[F⁄K]] [Nontrivial Ω[F'⁄K]]
    [HasCanonicalDivisor (K := K) (F := F)] [HasCanonicalDivisor (K := K) (F := F')]
    [HasPrincipalDivisors K F] [HasPrincipalDivisors K F']
    (hRT : ResidueTheorem K F) (hRT' : ResidueTheorem K F')
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (htr : TraceIntegralAlong φ hφ)
    (hfib : FibreResidueIdentityAlong φ hφ)
    {S₀ S₁ : Set (Place K F)} (hcover : S₀ ∪ S₁ = Set.univ)
    (ω : ↥(regularDifferentials K F))
    (hω' : Differential.pullbackAlong φ (ω : Ω[F⁄K]) ∈ regularDifferentials K F')
    (x' : cechH1 ((Place.restrictAlong φ hφ) ⁻¹' S₀) ((Place.restrictAlong φ hφ) ⁻¹' S₁) (0 :
      Divisor K F')) :
    serrePairing hRT' (preimage_restrictAlong_union_eq_univ φ hφ hcover)
        ⟨Differential.pullbackAlong φ (ω : Ω[F⁄K]), hω'⟩ x'
      = serrePairing hRT hcover ω (cechH1.traceAlong φ hφ htr S₀ S₁ x') := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x'
  exact hfib.offChart S₀ ω a.val

end AlgebraicCurve
