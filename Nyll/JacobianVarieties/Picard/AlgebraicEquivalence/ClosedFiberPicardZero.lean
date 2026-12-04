/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.JacobianVarieties.Picard.AlgebraicEquivalence.ClosedFibreAlgebraicEquivalence
public import Nyll.AlgebraicCurves.Geometry.Curves.SmoothProperCurveFiniteMapDataLeIsUnit
public import Nyll.AlgebraicCurves.Geometry.Picard.AlgebraicEquivalence.IsOpenSetOfAlgebraicEquivalenceFibre

/-! # Detecting Picard zero on the closed fibre -/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry.RelPicard

universe u

private theorem exists_factor_closedPoint_field
    {R K : Type u} [CommRing R] [IsLocalRing R] [Field K]
    (v : Spec (.of K) ⟶ Spec (.of R))
    (hv : v (IsLocalRing.closedPoint K) = IsLocalRing.closedPoint R) :
    ∃ w : Spec (.of K) ⟶ Spec (.of (IsLocalRing.ResidueField R)),
      w ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)) = v := by
  let φ := Spec.preimage v
  have hφ : Spec.map φ = v := Spec.map_preimage _
  have h := congrArg (fun p : PrimeSpectrum R => p.asIdeal) hv
  rw [← hφ] at h
  change (IsLocalRing.maximalIdeal K).comap φ.hom = IsLocalRing.maximalIdeal R at h
  rw [IsLocalRing.maximalIdeal_eq_bot] at h
  have hKer : RingHom.ker φ.hom = IsLocalRing.maximalIdeal R := h
  let f : IsLocalRing.ResidueField R →+* K :=
    Ideal.Quotient.lift _ φ.hom
      (fun z hz => show z ∈ RingHom.ker φ.hom from hKer.symm ▸ hz)
  use Spec.map (CommRingCat.ofHom f)
  rw [← Spec.map_comp, ← hφ]
  rfl

open JacobianVarieties.Picard.Proofs.ClosedFibreZero.GenericLeg in
/-- A bundle on a proper smooth pointed curve over a local base belongs to
Picard zero if its restriction to the closed fibre is trivial. -/
theorem fibrewiseAlgEquivZero_of_trivial_closedFiber
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (.of R))) c)
    (M : RigidifiedLineBundle c ε (𝟙 (Spec (.of R)))) :
    let s := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
    let ρ : SchemeHomOver s (𝟙 (Spec (.of R))) := ⟨s, Category.comp_id s⟩
    Nonempty ((M.pullbackAlong ρ).L ≅ (RigidifiedLineBundle.unit (c := c) (ε := ε) s).L) →
      FibrewiseAlgEquivZero M := by
  intro s ρ hM
  let t := 𝟙 (Spec (.of R))
  let P : Set (Spec (.of R)) := {x | ∀ (K : Type u) [Field K] [IsAlgClosed K]
    (v : Spec (.of K) ⟶ Spec (.of R)), Set.range v ⊆ {x} →
      IsAlgEquivZero (fibreAt c t v) (fibreModule c t v M.L)}
  have hP : IsOpen P :=
    isOpen_setOf_isAlgEquivZero_fibre R c ε
      (fun m => (SmoothProperCurve.exists_finiteMapData_le_isUnit R c ε m).imp
        (fun F h => h.1)) t M
  let U : (Spec (.of R)).Opens := ⟨P, hP⟩
  have hClosed : IsLocalRing.closedPoint R ∈ U := by
    change IsLocalRing.closedPoint R ∈ P
    intro K _ _ v hv
    obtain ⟨w, hw⟩ := exists_factor_closedPoint_field v
      (Set.mem_singleton_iff.mp (hv ⟨_, rfl⟩))
    exact isAlgEquivZero_fibre_of_factor c ρ M
      (RigidifiedLineBundle.unit (c := c) (ε := ε) s).L
      (fibrewiseAlgEquivZero_unit (c := c) (ε := ε) s) hM.some K w v hw.symm
  have hU : U = ⊤ := (IsLocalRing.closedPoint_mem_iff U).mp hClosed
  intro K _ _ v
  have hv : v (IsLocalRing.closedPoint K) ∈ U := by rw [hU]; trivial
  change v (IsLocalRing.closedPoint K) ∈ P at hv
  apply hv K v
  rintro _ ⟨z, rfl⟩
  rw [Subsingleton.elim z (IsLocalRing.closedPoint K)]
  exact Set.mem_singleton _

end AlgebraicGeometry.RelPicard
