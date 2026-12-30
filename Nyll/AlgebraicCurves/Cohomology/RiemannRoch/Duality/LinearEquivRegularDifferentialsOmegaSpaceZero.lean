/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.EqZeroOrEqWeilOfKaehlerSmul
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Duality.FiniteFinrankRegularDifferentialsEqGenus
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.IndexOfSpecialtyEqEllSub
public import Nyll.AlgebraicCurves.Cohomology.RiemannRoch.Index.StichtenothGenusExists
public import Nyll.AlgebraicCurves.Differentials.Kaehler.WeilDifferentialRankOne
public import Nyll.AlgebraicCurves.Differentials.Residues.Construction
public import Nyll.AlgebraicCurves.Differentials.Residues.WeilKaehlerAgreeResidueTheorem

/-! # Regular differentials and the zero-divisor Weil differential space -/

public section

namespace AlgebraicCurve

open AlgebraicCurves.Cohomology.RiemannRoch.Proofs.IndexOfSpecialtyEllSubRankOneMax

/-- Use the section space of a fixed canonical divisor as common coordinates. -/
theorem exists_linearEquiv_regularDifferentials_omegaSpace_zero {K : Type*}
  {F : Type*} [Field K] [Field F] [Algebra K F]
    [PerfectField K] [Algebra.EssFiniteType K F] [IsCurveOver K F]
    [HasCanonicalDivisor (K := K) (F := F)] [∀ v : Place K F, v.DCoordGenerates]
    [HasCanonicalLocalResidueKStar K F]
    (hC : ConstantsAreBase K F) (hRT : ResidueTheorem K F) :
    ∃ e : ↥(regularDifferentials K F) ≃ₗ[K] ↥(omegaSpace (K := K) (F := F) (0 : Divisor K F)),
      ∀ (ω : ↥(regularDifferentials K F)) (hω : (ω : Ω[F⁄K]) ≠ 0),
        ((e ω : ↥(omegaSpace (K := K) (F := F) (0 : Divisor K F))) : Module.Dual K ↥(adeleSpace K
          F))
          = weilOfKaehler K F hω := by
  have : Nonempty (Place K F) := (stichtenothGenusExists_of_isCurveOver hC).1
  obtain ⟨η, nonzero⟩ := exists_ne (0 : Ω[F⁄K])
  obtain ⟨nz, bounded, maximal⟩ :=
    (weilKaehlerAgree_of_residueTheorem (K := K) (F := F) (by intro _; exact hRT)) nonzero
  let W := canonicalDivisorOf nonzero
  let U := LSpace (W - 0)
  let regular : U ≃ₗ[K] regularDifferentials K F :=
    restrictDifferentialFrame nonzero U _ (fun c => by
      unfold U W
      rw [sub_zero]
      exact RegularDifferentialsFinrank.smul_mem_regularDifferentials_iff nonzero c)
  let residues : U ≃ₗ[K] omegaSpace (0 : Divisor K F) :=
    LinearEquiv.ofBijective (residuePairing K F W 0 bounded)
      ⟨residuePairing_injective W 0 bounded nz,
       residuePairing_surjective_of_rankOne_max
         (weilDifferentialRankOne_of_isCurveOver hC) bounded nz maximal 0⟩
  refine ⟨regular.symm.trans residues, ?_⟩
  intro ω
  obtain ⟨u, rfl⟩ := regular.surjective ω
  intro nonzeroForm
  have hu : u.val ≠ 0 := by
    intro zero
    apply nonzeroForm
    rw [show u = 0 from Subtype.ext zero]
    exact congrArg Subtype.val (map_zero regular)
  rw [LinearEquiv.trans_apply, regular.symm_apply_apply]
  exact (weilOfKaehler_smul nonzero hu).symm

end AlgebraicCurve
