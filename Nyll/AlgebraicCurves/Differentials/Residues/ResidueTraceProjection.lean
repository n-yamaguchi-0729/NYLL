/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.AlgebraicCurves.Differentials.Residues.FibreIdentity
public import Nyll.AlgebraicCurves.Differentials.Residues.FibreResidueIdentityAlong

/-! # Finite projection formula for residue sums -/

public section

namespace AlgebraicCurve

theorem
 sum_kaehlerResidueTerm_traceFunAlong_mul_eq_sum_kaehlerResidueTerm_traceAlong_smul_pullbackAlong
    {K F R : Type*} [Field K] [Field F] [Field R] [Algebra K F] [Algebra K R]
    [HasPrincipalDivisors K R] [HasCanonicalLocalResidueKStar K F] [HasCanonicalLocalResidueKStar K
      R]
    [∀ v : Place K F, v.DCoordGenerates] [∀ w : Place K R, w.DCoordGenerates] [Nontrivial Ω[F⁄K]]
      [Nontrivial Ω[R⁄K]]
    (α β : F →ₐ[K] R) (hα : α.toRingHom.IsIntegral) (hβ : β.toRingHom.IsIntegral)
    (hFα : FibreResidueIdentityAlong α hα) (hFβ : FibreResidueIdentityAlong β hβ) (hsep :
      SeparableAlong K β)
    (hΩ : ∀ η : Ω[R⁄K], ∃ (ω₁ : Ω[F⁄K]) (c : R), η = c • Differential.pullbackAlong β ω₁)
    (S : Finset (Place K F))
    (hS : ∀ w : Place K R, Place.restrictAlong α hα w ∈ S ↔ Place.restrictAlong β hβ w ∈ S)
    (g : F) (u : R) (ω : Ω[F⁄K]) :
    ∑ x ∈ S, kaehlerResidueTerm ω (diagonalHom K F (traceFunAlong α (β g * u))) x
      = ∑ z ∈ S, kaehlerResidueTerm (Differential.traceAlong β (u • Differential.pullbackAlong α
        ω)) (diagonalHom K F g) z := by
  classical
  let T := S.biUnion (Place.fiberAlong α hα)
  have above (w : Place K R) : w ∈ T ↔ w.restrictAlong α hα ∈ S := by
    simp only [T, Finset.mem_biUnion, Place.mem_fiberAlong]
    exact ⟨fun ⟨_, h, eq⟩ => eq.symm ▸ h, fun h => ⟨_, h, rfl⟩⟩
  obtain ⟨η, c, factor⟩ := hΩ (u • Differential.pullbackAlong α ω)
  have scalar : traceFunAlong β (c * β g) = traceFunAlong β c * g := by
    let : Algebra F R := algebraAlong β
    change Algebra.trace F R (c * algebraMap F R g) = Algebra.trace F R c * g
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have traced : Differential.traceAlong β (u • Differential.pullbackAlong α ω) =
      traceFunAlong β c • η := by
    rw [factor]
    exact Differential.traceAlong_smul_pullbackAlong β hsep c η
  rw [← hFα.sum_over S T above, traced]
  simp_rw [kaehlerResidueTerm_smul_diagonal, ← scalar]
  rw [← hFβ.sum_over S T (fun w => (above w).trans (hS w))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mul_comm (β g), ← kaehlerResidueTerm_smul_diagonal, factor,
    kaehlerResidueTerm_smul_diagonal]

end AlgebraicCurve
